import java.util.Properties

plugins {
    id("com.android.application")
}

// The game itself is the web version in the repository root. It is copied into the app's assets at build time,
// so there is one copy of the game and the app always ships what the web page ships.
abstract class SyncWeb : DefaultTask() {
    @get:InputFiles
    @get:PathSensitive(PathSensitivity.NAME_ONLY)
    abstract val web: ConfigurableFileCollection

    @get:InputFiles
    @get:PathSensitive(PathSensitivity.NAME_ONLY)
    abstract val fonts: ConfigurableFileCollection

    @get:OutputDirectory
    abstract val out: DirectoryProperty

    @get:Inject
    abstract val files: FileSystemOperations

    @TaskAction
    fun run() {
        files.sync {
            from(web)
            from(fonts) { into("fonts") }
            into(out.dir("www"))
        }
    }
}
val syncWeb = tasks.register<SyncWeb>("syncWeb") {
    val root = rootProject.layout.projectDirectory.dir("..")
    web.from(listOf("index.html", "privacy.html", "app.js", "content.js", "style.css", "geo.json").map { root.file(it) })
    fonts.from(root.dir("fonts").asFileTree)
}

// The upload key and its passwords are read from android/keystore.properties, which is never committed.
// Without that file a release build still works but comes out unsigned.
val keystoreFile = rootProject.file("keystore.properties")
val keystore = Properties().apply { if (keystoreFile.exists()) keystoreFile.inputStream().use { load(it) } }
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
        versionCode = 2
        versionName = "1.1"
    }

    signingConfigs {
        if (keystoreFile.exists()) create("upload") {
            storeFile = rootProject.file(keystore.getProperty("storeFile"))
            storePassword = keystore.getProperty("storePassword")
            keyAlias = keystore.getProperty("keyAlias")
            keyPassword = keystore.getProperty("keyPassword")
        }
    }

    buildTypes {
        release {
            isMinifyEnabled = false
            signingConfig = signingConfigs.findByName("upload")
        }
    }
    compileOptions {
        sourceCompatibility = JavaVersion.VERSION_11
        targetCompatibility = JavaVersion.VERSION_11
    }
}
