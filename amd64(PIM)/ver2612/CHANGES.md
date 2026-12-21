# Changes in MOCKA Version 2612

## What work has been done

### 64-bit conversion
* pointer types changed to 64-bit
* type `LONGCARD` reassigned to `CARDINAL64`
* type `LONGINT` reassigned to `INTEGER64`
* Mach-O support and -mach option added
* new AMD64 code generator description written
* i386 backend replaced with AMD64 backend
* runtime support libraries rewritten for AMD64
* backend integration
* cross-compiler for Linux 32-bit (derived from ver2610)
* self-hosting 64-bit compilers for Linux, BSD and MacOS
* bootstrap, build and test scripts for Linux, BSD and MacOS
* minimal DWARF debugging support (line numbers & procedures)
* full native Unicode support via pervasive `UNICHAR` type

### Documentation
* created updated MOCKA User Manual (Gihub wiki)
+++
