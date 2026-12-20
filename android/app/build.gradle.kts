plugins {
    id("com.android.application")
}

// The game itself is the web version in the repository root. It is copied into the app's assets at build time,
// so there is one copy of the game and the app always ships what the web page ships.
abstract class SyncWeb : DefaultTask() {
    @get:InputFiles
    @get:PathSensitive(PathSensitivity.NAME_ONLY)
    abstract val web: ConfigurableFileCollection

    @get:OutputDirectory
    abstract val out: DirectoryProperty

    @get:Inject
    abstract val files: FileSystemOperations

    @TaskAction
    fun run() {
        files.sync {
            from(web)
            into(out.dir("www"))
        }
    }
}
val syncWeb = tasks.register<SyncWeb>("syncWeb") {
    val root = rootProject.layout.projectDirectory.dir("..")
    web.from(listOf("index.html", "app.js", "content.js", "style.css", "geo.json").map { root.file(it) })
}
androidComponents {
    onVariants { variant ->
        variant.sources.assets?.addGeneratedSourceDirectory(syncWeb, SyncWeb::out)
    }
}

android {
    namespace = "com.braincamp.milepost"
    compileSdk {
        version = release(37)
    }

    defaultConfig {
        applicationId = "com.braincamp.milepost"
        minSdk = 30
        targetSdk = 37
        versionCode = 1
        versionName = "0.1"
    }

    buildTypes {
        release {
            isMinifyEnabled = false
        }
    }
    compileOptions {
        sourceCompatibility = JavaVersion.VERSION_11
        targetCompatibility = JavaVersion.VERSION_11
    }
}
