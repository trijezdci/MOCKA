# MOCKA amd64(PIM)

Transitional **64-bit Port** of the 32-bit MOCKA Modula-2 Compiler System, originally by GMD

## Purpose
The transitional 64-bit compiler will be used for the development and bootstrapping of the next generation 64-bit MOCKA compiler toolchain, implementing Modula-2 R10.

## Features
The transitional 64-bit compiler has feature parity with the 32-bit compiler.

For a feature overview refer to the [32-bit compiler's README page](../x86(PIM)/ver2610/README.md)

## Target Architecture
* AMD x86-64
* supports [ELF](https://en.wikipedia.org/wiki/Executable_and_Linkable_Format) and [Mach-O](https://en.wikipedia.org/wiki/Mach-O) binary formats
* generates [AT&T syntax](https://en.wikipedia.org/wiki/X86_assembly_language#Syntax) assembly output

## Operating System Support
* BSD
* Linux
* MacOS

## License

* GNU General Public License Version 2 (GPL2)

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
* 32-bit cross-compiler
* self-hosting 64-bit compiler
* testing build-scripts and compiler

## What work is being done now
* updating documentation

## What work remains to be done
* add DWARF debugging support for MacOS
* add pervasive functions `LENGTH`, `INT` and `FRAC`
* permit standalone definition modules without implementation
* remove `LREAL.s` runtime library, change call sites to using `VAL`

**Status:** December 13th, 2026

\[END OF FILE\]

