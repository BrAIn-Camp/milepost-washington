package com.braincamp.milepost

import android.app.AlarmManager
import android.app.Notification
import android.app.NotificationChannel
import android.app.NotificationManager
import android.app.PendingIntent
import android.content.BroadcastReceiver
import android.content.Context
import android.content.Intent
import android.content.SharedPreferences
import org.json.JSONObject
import java.time.LocalDate
import java.time.LocalDateTime
import java.time.ZoneId

/**
 * The daily reminder. The game decides what it says and when (see "Daily reminder" on its home screen) and
 * hands that over as JSON each time anything changes, including after every finished session:
 *   { on, hour, minute, days (0 = Sunday), title, text, skipPlayed, lastPlayed "YYYY-MM-DD" or null,
 *     streakText, streakLastText, streakUntil "YYYY-MM-DD" or null }
 * This object keeps the latest copy and keeps one alarm set for the next time the reminder is due.
 */
object Reminders {
    const val ASKED = "askedToNotify"
    private const val JSON = "reminder"
    private const val SHOWN = "shownOn"
    private const val CHANNEL = "daily"
    private const val NOTE_ID = 1
    const val ACTION_FIRE = "com.braincamp.milepost.REMIND"

    fun prefs(ctx: Context): SharedPreferences = ctx.getSharedPreferences("milepost", Context.MODE_PRIVATE)
    fun save(ctx: Context, json: String) { prefs(ctx).edit().putString(JSON, json).apply() }
    private fun load(ctx: Context): JSONObject? = try { prefs(ctx).getString(JSON, null)?.let { JSONObject(it) } } catch (e: Exception) { null }
    fun isOn(ctx: Context): Boolean = load(ctx)?.optBoolean("on") == true
    fun canNotify(ctx: Context): Boolean = ctx.getSystemService(NotificationManager::class.java).areNotificationsEnabled()

    private fun date(o: JSONObject, key: String): LocalDate? =
        try { if (o.isNull(key)) null else LocalDate.parse(o.getString(key)) } catch (e: Exception) { null }

    /** The next moment the reminder is due, or null if it is off. Days already played are passed over when asked to. */
    fun next(o: JSONObject, now: LocalDateTime): LocalDateTime? {
        if (!o.optBoolean("on")) return null
        val days = o.optJSONArray("days") ?: return null
        val wanted = (0 until days.length()).map { days.optInt(it, -1) }.toSet()
        val played = if (o.optBoolean("skipPlayed")) date(o, "lastPlayed") else null
        for (i in 0..7L) {
            val day = now.toLocalDate().plusDays(i)
            if (day.dayOfWeek.value % 7 !in wanted || day == played) continue
            val at = day.atTime(o.optInt("hour", 19).coerceIn(0, 23), o.optInt("minute", 0).coerceIn(0, 59))
            if (at.isAfter(now)) return at
        }
        return null
    }

    /**
     * What to say about the streak on a given day. Nothing on a day already played, or once the streak has ended;
     * "day N is waiting" the day after; and on the last day that still saves it, the line that says so.
     */
    fun streakLine(o: JSONObject, today: LocalDate): String? {
        val played = date(o, "lastPlayed") ?: return null
        val until = date(o, "streakUntil") ?: return null
        if (!today.isAfter(played) || today.isAfter(until)) return null
        val line = if (today == until) o.optString("streakLastText").ifBlank { o.optString("streakText") } else o.optString("streakText")
        return line.takeIf { it.isNotBlank() }
    }

    private fun alarmIntent(ctx: Context, code: Int): PendingIntent = PendingIntent.getBroadcast(ctx, code,
        Intent(ctx, ReminderReceiver::class.java).setAction(ACTION_FIRE), PendingIntent.FLAG_UPDATE_CURRENT or PendingIntent.FLAG_IMMUTABLE)

    /** Sets (or clears) the alarms for the next reminder. Safe to call at any time. */
    fun schedule(ctx: Context) {
        val alarms = ctx.getSystemService(AlarmManager::class.java)
        val at = load(ctx)?.let { next(it, LocalDateTime.now()) }
        if (at == null) { alarms.cancel(alarmIntent(ctx, 0)); alarms.cancel(alarmIntent(ctx, 1)); return }
        val millis = at.atZone(ZoneId.systemDefault()).toInstant().toEpochMilli()
        // Exact alarms need a permission meant for clocks and calendars, so two ordinary ones are used instead:
        // one that arrives within ten minutes while the phone is awake or lightly asleep, and one that still
        // gets through (up to an hour late) when the phone is in deep sleep. Whichever comes first shows the
        // reminder; the other finds it already shown.
        alarms.setWindow(AlarmManager.RTC_WAKEUP, millis, 10 * 60 * 1000L, alarmIntent(ctx, 0))
        alarms.setAndAllowWhileIdle(AlarmManager.RTC_WAKEUP, millis, alarmIntent(ctx, 1))
    }

    /** Shows the reminder now. A real one is dropped if today has been played since the alarm was set. */
    fun show(ctx: Context, test: Boolean = false) {
        val o = load(ctx) ?: return
        val today = LocalDate.now()
        if (!test && (!o.optBoolean("on") || (o.optBoolean("skipPlayed") && date(o, "lastPlayed") == today))) return
        if (!canNotify(ctx)) return
        if (!test) {
            if (prefs(ctx).getString(SHOWN, null) == today.toString()) return
            prefs(ctx).edit().putString(SHOWN, today.toString()).apply()
        }
        val manager = ctx.getSystemService(NotificationManager::class.java)
        manager.createNotificationChannel(NotificationChannel(CHANNEL, ctx.getString(R.string.channel_daily), NotificationManager.IMPORTANCE_DEFAULT)
            .apply { description = ctx.getString(R.string.channel_daily_about) })
        val streak = streakLine(o, today)
        val text = listOfNotNull(o.optString("text").ifBlank { "Time for today’s Milepost session." }, streak).joinToString(" ")
        val open = PendingIntent.getActivity(ctx, 0, Intent(ctx, MainActivity::class.java).addFlags(Intent.FLAG_ACTIVITY_SINGLE_TOP),
            PendingIntent.FLAG_UPDATE_CURRENT or PendingIntent.FLAG_IMMUTABLE)
        manager.notify(NOTE_ID, Notification.Builder(ctx, CHANNEL)
            .setSmallIcon(R.drawable.ic_stat_milepost)
            .setColor(ctx.getColor(R.color.sign))
            .setContentTitle(o.optString("title").ifBlank { ctx.getString(R.string.app_name) })
            .setContentText(text)
            .setStyle(Notification.BigTextStyle().bigText(text))
            .setContentIntent(open)
            .setAutoCancel(true)
            .build())
    }
}

/** Fires the reminder, and puts the alarm back after a restart, a clock change or an app update. */
class ReminderReceiver : BroadcastReceiver() {
    override fun onReceive(ctx: Context, intent: Intent) {
        if (intent.action == Reminders.ACTION_FIRE) Reminders.show(ctx)
        Reminders.schedule(ctx)
    }
}
