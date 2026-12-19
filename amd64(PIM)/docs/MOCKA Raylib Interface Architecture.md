# MOCKA Raylib Interface Architecture

## Design Principles
* **Single-purpose modules:** ~27 fine-grained modules averaging 15–25 procedures each.
* **ABI separation:** Low-level `FOREIGN` C bindings (`*C.def`) decoupled from idiomatic Modula-2 wrappers (`*.def` / `*.mod`) where open arrays (`ARRAY OF CHAR`, `ARRAY OF UNICHAR`) or status enums are needed.
* **Native Unicode integration:** `RayFont` and `RayText` bind directly to Raylib's 32-bit codepoint APIs using MOCKA's pervasive `UNICHAR` type.
* **Re-exporting aggregators:** Curated `IMPORT ...+` modules let users pull in an entire subsystem with a single import.

---

## Module Hierarchy (27 Leaf Modules + 4 Aggregators)

### 1. Core Types & Constants (4 modules)
* `RayColor` — `Color` record (`r, g, b, a : SYSTEM.BYTE`), `rgb`/`rgba` constructors, and `CAST(Color, 0xAABBGGRR)` constants.
* `RayGeometry` — `Vector2`, `Vector3`, `Vector4`, `Rectangle`, `Matrix`, and constructors.
* `RayKeys` — `Key` and `MouseButton` enumeration types.
* `RayFlags` — Window config flags, trace log levels, and blend mode enums.

### 2. Window, Display & Input (9 modules)
* `RayWindow` — Window creation/destruction, resizing, HiDPI/Retina scaling, monitor queries.
* `RayCanvas` — Frame lifecycle (`BeginDrawing`, `EndDrawing`, `ClearBackground`), scissor clipping, blend modes.
* `RayTiming` — `SetTargetFPS`, `fps`, `frameTime`, elapsed time.
* `RayClipboard` — System clipboard read/write (`GetClipboardText`, `SetClipboardText`) and file drag-and-drop.
* `RayCursor` — Cursor visibility, locking, and cursor shapes (arrow, I-beam, resize, hand).
* `RayKeyboard` — Key state polling and Unicode character queue (`GetUnicharPressed() : UNICHAR`).
* `RayMouse` — Mouse position, delta, wheel movement, and button states.
* `RayGamepad` — Gamepad detection, axes, and buttons.
* `RayTouch` — Multi-touch coordinates and gesture recognition.

### 3. 2D Graphics, Text & Fonts (5 modules)
* `RayShapes` — Lines, rectangles, rounded rectangles, circles, ellipses, triangles, polygons.
* `RaySplines` — Linear, Bezier, Catmull-Rom, and B-spline drawing and point evaluation.
* `RayCollision2D` — Point-in-rect, rect-rect, circle-rect, and line intersection checks.
* `RayFont` — Font loading (`LoadFontEx` with `ARRAY OF UNICHAR` codepoint sets), glyph info, font atlas generation.
* `RayText` — Native `UNICHAR`, `ARRAY OF UNICHAR`, and `ARRAY OF CHAR` text rendering and measurement.

### 4. Images & GPU Textures (4 modules)
* `RayImage` — CPU `Image` loading/saving, pixel read/write, resizing, cropping, format conversion.
* `RayImageDraw` — CPU-side drawing primitives onto `Image` buffers.
* `RayTexture` — GPU `Texture2D` upload, rendering (`DrawTexturePro`), filtering/wrapping.
* `RayRenderTexture` — Off-screen `RenderTexture2D` framebuffers for cached UI panels and viewports.

### 5. Optional Subsystems: Audio, 3D & GUI (5 modules)
* `RayAudioDevice` — Audio device initialization and master volume.
* `RaySound` — Short sound effects (`Sound`, `Wave`).
* `RayMusic` — Streaming audio (`Music`).
* `Ray3D` — `Camera3D`, meshes, `.gltf`/`.obj` models, 3D collisions, and shaders *(can be split further into `RayCamera3D`, `RayModels3D`, `RayShaders`)*.
* `RayGui` — Immediate-mode GUI widgets (`Button`, `TextBox`, `ScrollPanel`, `ListView`, themes/styles).

---

## Curated `IMPORT+` Aggregator Modules

### `RaylibGUI.def` (Desktop GUI & Editor Suite — 18 leaf modules)
```modula2
DEFINITION MODULE RaylibGUI;
IMPORT
  RayColor+, RayGeometry+, RayKeys+, RayFlags+,
  RayWindow+, RayCanvas+, RayTiming+, RayClipboard+, RayCursor+,
  RayKeyboard+, RayMouse+,
  RayShapes+, RayCollision2D+,
  RayFont+, RayText+,
  RayTexture+, RayRenderTexture+,
  RayGui+;
END RaylibGUI.
```

### `Raylib2D.def` (2D Graphics & Games)
```modula2
DEFINITION MODULE Raylib2D;
IMPORT
  RayColor+, RayGeometry+, RayKeys+, RayFlags+,
  RayWindow+, RayCanvas+, RayTiming+, RayCursor+,
  RayKeyboard+, RayMouse+, RayGamepad+, RayTouch+,
  RayShapes+, RaySplines+, RayCollision2D+,
  RayFont+, RayText+,
  RayImage+, RayImageDraw+, RayTexture+, RayRenderTexture+;
END Raylib2D.
```

### `RaylibAudio.def` (Audio Subsystem)
```modula2
DEFINITION MODULE RaylibAudio;
IMPORT RayAudioDevice+, RaySound+, RayMusic+;
END RaylibAudio.
```

### `Raylib.def` (Full Top-Level Aggregator)
```modula2
DEFINITION MODULE Raylib;
IMPORT Raylib2D+, RaylibAudio+, Ray3D+, RayGui+;
END Raylib.
```
# EOF
