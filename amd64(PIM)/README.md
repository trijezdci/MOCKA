# MOCKA amd64(PIM)

Transitional **64-bit Port** of the 32-bit MOCKA Modula-2 Compiler System, originally by GMD

## Purpose
The transitional 64-bit compiler will be used for the development and bootstrapping of the next generation 64-bit MOCKA compiler toolchain, implementing Modula-2 R10.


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

## Documentation

* Online [MOCKA User Manual (2026)](https://trijezdci.codeberg.page/MOCKA/index.html)
* Print (PDF) [MOCKA User Manual (2026)](https://github.com/trijezdci/MOCKA/blob/master/amd64(PIM)/docs/MOCKA%20User%20Manual%20(2026).pdf)

## Latest Version

### Version 2612

* repository: [ver2612](./ver2612)
* change log: [CHANGES.md](./ver2612/CHANGES.md)
* feature parity with the 32-bit compiler version 2610


## Language

### Base Dialect
* 3rd edition of Wirth's Programming in Modula-2 (aka PIM3)

## Extensions

### GMD Extensions
* Conditional compilation
* Lowline `_` in identifiers
* Types `BYTE`, `SHORTCARD`, `SHORTINT` and `LONGCARD`
* `FOREIGN DEFINITION MODULE` syntax for interfacing to C

### Fixed Width Whole Number Types

* `CARDINAL16`, `CARDINAL32`, `CARDINAL64`
* `INTEGER16`, `INTEGER32`, `INTEGER64`

where

* `SHORTCARD` -> `CARDINAL16` and `SHORTINT` -> `INTEGER16`
* `CARDINAL` -> `CARDINAL32` and `INTEGER` -> `INTEGER32`
* `LONGCARD` -> `CARDINAL64` and `LONGINT` -> `INTEGER64`

### Number Literals

* support for octal literals has been removed
* support for `0x` prefixed radix-16 literals has been added


### Pervasive Procedures

* safe type transfer function `VAL()` supports all built-in types
* truncated whole number math `LOG2()`, `POW2()`, `LOG10()`, `POW10()`

### Built-in Procedures in Module SYSTEM

* unsafe type transfer function `SYSTEM.CAST()`
* bitwise operations `SYSTEM.BWAND()`, `SYSTEM.BWOR()`, `SYSTEM.BWNOT()`
* bitshift operations  `SYSTEM.SHL()`, `SYSTEM.SHR()`, `SYSTEM.ASHR()`

### Operators

* synonyms `~`, `&` and `<>` have been removed
* type conversion operator `::` has been added

### Private Modules

* syntax in support of private modules has been added

```modula-2
DEFINITION MODULE PrivateAPI PRIVATE TO ClientA, ClientB, ClientC;
(* This module can only be imported by the modules in the client list *)
```

### Re-Export

* syntax in support of re-export on import has been added

```modula-2
IMPORT Foo+, Bar+, Baz; (* Foo and Bar are re-exported on import *)
```

## Unicode Support

Full Unicode support natively in the 64-bit compiler

* pervasive type `UNICHAR` with value range `[ 0u0 .. 0u10FFF]`
* pervasive function `UCHR()` to return a unichar value by code point
* pervasice function `LENGTH()` to return the length of character strings
* radix-16 (hexadecimal) numeric charater code literals with prefix `0u`
* additional I/O library procedures for `UNICHAR` and `ARRAY OF UNICHAR`

## Pragmas

* compiler option pragmas `<*mocka.option=range*>`
* source file encoding pragma `<*ENCODING="UTF8`*>
* foreign function interface pramga `<*FFI="C"*>`

## Utilities

* Modula-2 Template Engine (m2te)
* Formatter, a source code formatting utility
* SyntaxViz, creates syntax diagrams from EBNF
* a conversion utility to convert source files containing removed syntax

## Documentation

* Online [MOCKA User Manual (2026)](https://trijezdci.codeberg.page/MOCKA/index.html)
* Print [MOCKA User Manual (2026)](https://github.com/trijezdci/MOCKA/blob/master/amd64(PIM)/docs/MOCKA%20User%20Manual%20(2026).pdf)

## Release Packages

* released packages for FreeBSD (ports). Linux (.deb), and MacOS (.pkg) 

## What work remains to be done

* full DWARF v4 debugging support
* add pervasive functions `SGN()`, `INT()` and `FRAC()`
* remove `LREAL.s` runtime library, change call sites to use `VAL`

**Status:** December 22th, 2026

\[END OF FILE\]

