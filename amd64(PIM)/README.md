# MOCKA amd64(PIM)

Transitional **64-bit Port** of the 32-bit MOCKA Modula-2 Compiler System, originally by GMD

## Purpose
The transitional 64-bit compiler will be used for the development and bootstrapping of the next generation 64-bit MOCKA compiler toolchain, implementing Modula-2 R10.

## Features
The transitional 64-bit compiler has feature parity with the 32-bit compiler.

## Target Architecture
* AMD x86-64
* supports ELF and Mach-O conventions
* generates [AT&T syntax](https://en.wikipedia.org/wiki/X86_assembly_language#Syntax) assembly output

## What work has been done

### 64-bit conversion
* pointer types changed to 64-bit
* type `LONGCARD` reassigned to `CARDINAL64`
* type `LONGINT` reassigned to `INTEGER64`
* Mach-O support and -mach option added
* new AMD64 code generator description written
* i386 backend replaced with AMD64 backend
* runtime support libraries rewritten for AMD64
* cross compiler to 64-bit compiled and built

## What work is being done now
* setting up 64-bit environment for bootstrapping and testing

## What work remains to be done
* bootstrap self-hosting compiler on 64-bit
* testing the self-hosting compiler

**Note:** the 64-bit repository has not been populated yet

**Status:** December 8th, 2026

\[END OF FILE\]

