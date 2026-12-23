package com.braincamp.milepost

import android.Manifest
import android.annotation.SuppressLint
import android.app.Activity
import android.content.ActivityNotFoundException
import android.content.Intent
import android.graphics.Color
import android.os.Build
import android.os.Bundle
import android.view.ViewGroup
import android.view.WindowInsets
import android.webkit.JavascriptInterface
import android.webkit.WebResourceRequest
import android.webkit.WebResourceResponse
import android.webkit.WebView
import android.webkit.WebViewClient
import android.widget.FrameLayout
import android.window.OnBackInvokedCallback
import android.window.OnBackInvokedDispatcher
import java.io.ByteArrayInputStream
import java.io.IOException

/**
 * The whole app is one screen: the web game, served to a WebView from the app's own files.
 * Nothing is loaded from the network. The page talks to the app through [Bridge] (window.MilepostNative),
 * which is how the daily reminder set up in the game becomes a real Android notification.
 */
class MainActivity : Activity() {
    private lateinit var web: WebView
    private var backCallback: OnBackInvokedCallback? = null

    @SuppressLint("SetJavaScriptEnabled")
    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        web = WebView(this)
        val frame = FrameLayout(this)
        frame.setBackgroundColor(Color.parseColor("#F8F9F6"))
        frame.addView(web, ViewGroup.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT))
        setContentView(frame)

        // The app draws edge to edge, so keep the game clear of the status bar, the navigation bar,
        // any display cutout and the keyboard. (Padding on a WebView itself does not move the page.)
        frame.setOnApplyWindowInsetsListener { view, insets ->
            val bars = insets.getInsets(WindowInsets.Type.systemBars() or WindowInsets.Type.displayCutout() or WindowInsets.Type.ime())
            view.setPadding(bars.left, bars.top, bars.right, bars.bottom)
            WindowInsets.CONSUMED
        }

        web.settings.apply {
            javaScriptEnabled = true
            domStorageEnabled = true   // progress is kept in localStorage
            allowFileAccess = false
            allowContentAccess = false
            setSupportZoom(false)
            textZoom = 100
        }
        web.webViewClient = AssetClient()
        web.addJavascriptInterface(Bridge(), "MilepostNative")
        if (savedInstanceState == null || web.restoreState(savedInstanceState) == null) web.loadUrl(START)
        Reminders.schedule(this)
    }

    override fun onSaveInstanceState(outState: Bundle) {
        super.onSaveInstanceState(outState)
        web.saveState(outState)
    }

    override fun onResume() {
        super.onResume()
        // Permission may have been changed in Android settings while the app was in the background.
        web.evaluateJavascript("window.milepostNativeChanged && window.milepostNativeChanged()", null)
    }

    override fun onRequestPermissionsResult(requestCode: Int, permissions: Array<out String>, grantResults: IntArray) {
        super.onRequestPermissionsResult(requestCode, permissions, grantResults)
        if (requestCode != ASK_NOTIFY) return
        Reminders.schedule(this)
        web.evaluateJavascript("window.milepostNativeChanged && window.milepostNativeChanged()", null)
    }

    /** Asks for the notification permission once. After a refusal Android will not show the dialog again. */
    private fun askToNotify() {
        if (Build.VERSION.SDK_INT < 33 || Reminders.canNotify(this)) return
        Reminders.prefs(this).edit().putBoolean(Reminders.ASKED, true).apply()
        requestPermissions(arrayOf(Manifest.permission.POST_NOTIFICATIONS), ASK_NOTIFY)
    }

    /** While the game is away from its home screen, the system back gesture means "back to the map". */
    private fun setBackHandling(on: Boolean) {
        if (Build.VERSION.SDK_INT < 33) { backToMap = on; return }
        if (on && backCallback == null) {
            val cb = OnBackInvokedCallback { goBack() }
            onBackInvokedDispatcher.registerOnBackInvokedCallback(OnBackInvokedDispatcher.PRIORITY_DEFAULT, cb)
            backCallback = cb
        } else if (!on) {
            backCallback?.let { onBackInvokedDispatcher.unregisterOnBackInvokedCallback(it) }
            backCallback = null
        }
    }

    private var backToMap = false

    @Deprecated("Used on Android 12 and older, which have no back-callback dispatcher.")
    override fun onBackPressed() {
        if (backToMap) goBack()
        else @Suppress("DEPRECATION") super.onBackPressed()
    }

    /** Back inside the game goes to its map. Back from the privacy page or a licence text goes to the game. */
    private fun goBack() {
        if (web.url == START) web.evaluateJavascript("window.milepostBack && window.milepostBack()", null)
        else web.loadUrl(START)
    }

    /** Serves the bundled game at https://appassets.androidplatform.net/ and answers everything else with nothing. */
    private inner class AssetClient : WebViewClient() {
        override fun shouldInterceptRequest(view: WebView, request: WebResourceRequest): WebResourceResponse {
            val url = request.url
            if (url.host == HOST) {
                val path = url.path.orEmpty().trimStart('/').ifEmpty { "index.html" }
                val type = MIME[path.substringAfterLast('.', "")]
                if (type != null && !path.contains("..")) {
                    try {
                        return WebResourceResponse(type, if (type.startsWith("font/")) null else "utf-8", assets.open("www/$path"))
                    } catch (e: IOException) { /* fall through to the empty answer */ }
                }
            }
            // Anything else gets an empty answer. The app has no network access and nothing in the game needs it.
            return WebResourceResponse("text/plain", "utf-8", 404, "Not found", emptyMap(), ByteArrayInputStream(ByteArray(0)))
        }

        /** The game's own pages stay here. A link to anywhere else, when tapped, opens in the phone's browser. */
        override fun shouldOverrideUrlLoading(view: WebView, request: WebResourceRequest): Boolean {
            val url = request.url
            if (url.host == HOST) return false
            if (request.hasGesture() && (url.scheme == "https" || url.scheme == "http")) {
                try { startActivity(Intent(Intent.ACTION_VIEW, url)) } catch (e: ActivityNotFoundException) { /* no browser on this phone */ }
            }
            return true
        }

        /** The privacy page and the licence texts cannot say which screen they are, so back is taken care of here. */
        override fun onPageFinished(view: WebView, url: String?) {
            if (url != null && url != START) setBackHandling(true)
        }
    }

    /** window.MilepostNative. Called from the page's own thread, so anything touching views hops to the UI thread. */
    private inner class Bridge {
        @JavascriptInterface
        fun setReminder(json: String) {
            Reminders.save(this@MainActivity, json)
            runOnUiThread {
                if (Reminders.isOn(this@MainActivity)) askToNotify()
                Reminders.schedule(this@MainActivity)
            }
        }

        @JavascriptInterface
        fun notifyState(): String = when {
            Reminders.canNotify(this@MainActivity) -> "granted"
            Reminders.prefs(this@MainActivity).getBoolean(Reminders.ASKED, false) -> "denied"
            else -> "ask"
        }

        @JavascriptInterface
        fun testReminder(json: String) {
            Reminders.save(this@MainActivity, json)
            runOnUiThread {
                if (Reminders.canNotify(this@MainActivity)) Reminders.show(this@MainActivity, test = true) else askToNotify()
            }
        }

        @JavascriptInterface
        fun version(): String = packageManager.getPackageInfo(packageName, 0).versionName.orEmpty()

        @JavascriptInterface
        fun setScreen(name: String) {
            runOnUiThread { setBackHandling(name != "home") }
        }
    }

    private companion object {
        const val HOST = "appassets.androidplatform.net"
        const val START = "https://$HOST/index.html"
        const val ASK_NOTIFY = 1
        val MIME = mapOf("html" to "text/html", "js" to "text/javascript", "css" to "text/css", "json" to "application/json",
            "woff2" to "font/woff2", "txt" to "text/plain")
    }
}
