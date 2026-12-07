# MOCKA amd64(PIM)

Transitional **64-bit Port** of the 32-bit MOCKA Modula-2 Compiler System, originally by GMD

## Purpose
The transitional 64-bit compiler will be used for the development and bootstrapping of the next generation 64-bit MOCKA compiler toolchain, implementing Modula-2 R10.

## Features
The transitional 64-bit compiler will have feature parity with the 32-bit compiler.

## Target Architecture
* AMD x86-64
* will generate [AT&T syntax](https://en.wikipedia.org/wiki/X86_assembly_language#Syntax) assembly output

## What work is being done

### 64-bit conversion
* reassign `LONGCARD` to `CARDINAL64` and `LONGINT` to `INTEGER64`
* change all pointer types to 64-bit
* rewrite runtime support libraries for AMD64
* derive a code generator description for AMD64
* generate a new AMD64 backend and replace the i386 backend

**Note:** type `BITSET` will remain 32-bit

**Status:** work in progress, repository not yet populated

\[END OF FILE\]

