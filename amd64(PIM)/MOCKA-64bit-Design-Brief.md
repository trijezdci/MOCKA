# MOCKA 64-bit Conversion Project

## Architectural Design Brief

### 1. Project Overview & Status
- **Objective:** Port the 32-bit GMD MOCKA Modula-2 compiler (`x86(PIM)`, `ver2610`) to a feature-parity 64-bit transitional compiler (`amd64(PIM)`, `ver2612`) targeting x86-64 (ELF and Mach-O).
- **Purpose:** Serve as the transitional bootstrap toolchain for the next-generation 64-bit Modula-2 R10 compiler rewrite (`MOCKA64`), rather than a long-term maintained product.
- **Completed Stages:**
  1. **Preparation (Completed):** Authored clean BEG code generator descriptions (`amd64-sysv.cgd`) for the future Modula-2 R10 rewrite, learning BEG internals in the process.
  2. **32-bit Foundation (Completed — `x86(PIM)`, `ver2610`):** Implemented composite 64-bit integer/cardinal arithmetic libraries (`INT64`, `CARD64`) and integrated them into the 32-bit compiler alongside dialect cleanups and minor extensions.
  3. **32-bit Hosted Cross-Compiler (Completed — `ver2612`):** Merged AMD64 assembly emit sequences into `i386.cgd` (retaining the MOBIL middle layer) to create `amd64-mobil.cgd`, generated the backend, and debugged the 32-bit-hosted cross-compiler.
- **Current Stage (In Progress):**
  4. **Self-Hosted 64-bit Compiler Debugging (`ver2612`):** Bootstrapping and debugging the native 64-bit self-hosting compiler (`mocka2612-amd64`) on `ubuntu64`.

### 2. Development Environment & Directory Layout
- **Host:** Intel MacBook Air (2017) running macOS Monterey.
- **Build VMs (QEMU):**
  - `ubuntu` (32-bit Ubuntu 18.04): Runs the 32-bit compiler (`ver2610`) and 32-bit-hosted cross-compiler.
  - `ubuntu64` (64-bit Ubuntu 24.04): Runs the native 64-bit self-hosting compiler (`ver2612`).
- **Shared Mounts & Paths:**
  - Both VMs share the Mac's MOCKA tree at `/mnt/mocka32` and local temporary directory at `/mnt/tmp` (also mounted at `/mnt/mactmp` on `ubuntu64`).
  - `/mnt/mocka32/ver2610`: 32-bit MOCKA source tree.
  - `/mnt/mocka32/ver2612`: 64-bit MOCKA source tree.

### 3. BEG & Code Modification Workflow
- **BEG Code Generator Descriptions (`.cgd`):**
  - `i386.cgd`: Original 32-bit x86 BEG specification.
  - `amd64-mobil.cgd`: Transitional 64-bit BEG specification (with MOBIL IR) for `ver2612`.
  - `amd64-sysv.cgd`: Clean 64-bit BEG specification for the next-generation `MOCKA64` rewrite.
- **Direct Editing & Back-Porting Strategy:** During active debugging, edits are applied directly to the BEG-generated Modula-2 modules (e.g., `Emit.mod`, `GcgTab.mod`) rather than immediately editing `amd64-mobil.cgd`. Once verified, `diff` is run between the modified sources and the original BEG outputs so changes can be cleanly ported back into `amd64-mobil.cgd` and regenerated until they match.
- **Formatting Discipline:** Original MOCKA source formatting is erratic. Every modified section is reformatted during debugging so the code remains clear and readable.

### 4. Strict Modula-2 Formatting & Dialect Rules
All Modula-2 code suggestions and edits must strictly follow these rules (derived from `Formatter.mod`):

#### Formatting & Layout
- **Indentation:** Strictly **2 spaces** per indentation level; **80-character** maximum line width.
- **Procedure / Function Signatures vs. Calls:**
  - **Signatures (declarations):** Place a space between the procedure identifier and `(`, and a space before `)` (e.g., `PROCEDURE Foo ( x : INTEGER );`) for low-cognitive-load readability.
  - **Calls:** Do **not** place a space between the procedure identifier and `(` or before `)` (e.g., `Foo(x);`) to keep code blocks horizontally compact.
- **Scope End Comments:** Close control blocks with explicit comments: `END (* IF *)`, `END (* CASE *)`, `END (* WHILE *)`, `END (* FOR *)`, `END (* LOOP *)`, `END (* WITH *)`, `END (* RECORD *)`.
- **Operator Spacing & Wrapping:**
  - Keep unary `+`, `-`, and `NOT` attached to their operand (e.g., `BY -1`, `NOT done`).
  - Wrap long expressions **before** binary operators (`AND`, `OR`, `DIV`, `MOD`, `IN`, relational, and arithmetic operators).
  - No space before `;`, `,`, `]`, `.`, or `^`.

#### Language Dialect & Type Transfers
- **Removed Syntax (Never Use):**
  - Synonyms `~`, `&`, and `<>` have been removed — always use `NOT`, `AND`, and `#`.
  - Octals have been removed — use decimal/hexadecimal literals and `CHR()`.
  - `TRUNC` and `FLOAT` deprecated — use `VAL(TargetType, expr)`.
  - PIM-style cast syntax `TargetType(expr)` — use `SYSTEM.CAST(TargetType, expr)`.
- **Bitwise & Shift Intrinsics (in `SYSTEM`):** `BWAND`, `BWOR`, `BWNOT`, `SHL`, `SHR`, `ASHR`.
- **Fixed-Width Type Mapping:**
  - `SHORTCARD` -> `CARDINAL16`
  - `CARDINAL` -> `CARDINAL32`
  - `LONGCARD` -> `CARDINAL64`
  - `SHORTINT` -> `INTEGER16`
  - `INTEGER` -> `INTEGER32`
  - `LONGINT` -> `INTEGER64`

### 5. Architectural Constraints (Lowering & Constant Folding)
- **BEG AST-to-IR Lowering & Relaxed Typing:** MOCKA performs AST-to-IR lowering inside BEG's BURS rules alongside C-like "relaxed" type promotion, which can select unexpected intermediate rules/modes during lowering.
- **Constant Folding (`SuValues`):** `SuValues` represents compile-time values using a tagged variant record (`Value`) and `"ambiguous types"` (`RangeSIorLI`, `RangeSIorSCorLIorLC`, `RangeSCorLIorLC`, `RangeLIorLC`, `RangeSRorLR`). Composite types `CARD64T` and `INT64T`have been added for 64-bit integer support in the 32-bit compiler. Replacing `SuValues` with a 128-bit accumulator would be desirable but is out of scope for this transitional bootstrap compiler, so we work within the existing variant-record design.

### 6. Current Debugging State (`ver2612` on `ubuntu64`)
- **Completed Fixes:**
  - Configured `Ubuntu64 VM (SSH)` and `Ubuntu64 VM (TTY)` profiles and mounted `/mnt/mocka32` and `/mnt/mactmp` on `ubuntu64`.
  - fixed `mocka2612-amd64 -version` segfault in `MockaArgs_GetArg` (`rdx = 0x8000ffffe0f8`).
  - Patched `GetArgs` and `GetEnv` in `/mnt/mocka32/ver2612/lib/M2RTS.s` to use System V AMD64 ABI registers (`%rdi`, `%rsi`) instead of stack offsets `8(%rsp)` and `16(%rsp)`.
  - Countless patches to fix type errors caused by unexpected type promotion outcomes through BURS rule selection, exacerbated by the weird overlay scheme for constant folding.
- **Active Issue Identified (`Emit.mod` Sign-Extension Bug):**
  - **Root Cause:** In `Emit.mod` (Rule 16, `RegOrCMemOrIm -> reg`), loading a `SignedLong` (`32-bit`) value (such as `-264` for a `DISPLAY_` frame offset) emits `movl $-264, %eax`, which **zero-extends** bits 32..63 (`0x00000000fffffef8`) instead of sign-extending (`0xfffffffffffffef8`), corrupting 64-bit pointer additions (`addq DISPLAY_(%rip), %rax`).
  - **Planned Fix & Next Step:** Inspect `AssAdrMode` and Rule 16 in `Emit.mod` to confirm operand representation (`Mconst` vs. register/memory) and emit `movq $imm32, %r64` for `SignedLong` constants and `movslq src, %r64` for `SignedLong` register/memory operands.
