# MOCKA x86(PIM)

32-bit MOCKA Modula-2 Compiler System, originally by GMD

## Target Architecture
* Intel x86 32-bit
* supports [ELF](https://en.wikipedia.org/wiki/Executable_and_Linkable_Format) binary format
* generates [AT&T syntax](https://en.wikipedia.org/wiki/X86_assembly_language#Syntax) assembly output

## Operating System Support
* Linux and BSD with [ELF](https://en.wikipedia.org/wiki/Executable_and_Linkable_Format) executable and linkable format

## License

* GNU General Public License Version 2 (GPL2)

## Latest 32-bit Version

### Version 2610

* repository: [ver2610](./ver2610)
* change log: [CHANGES.md](./ver2610/CHANGES.md)

## Language

### Base Dialect
* 3rd edition of Wirth's Programming in Modula-2 (aka PIM3)

## Extensions

### GMD Extensions
* `%` pragmas
* Conditional compilation
* Lowline `_` in identifiers
* Types `BYTE`, `SHORTCARD`, `SHORTINT` and `LONGCARD`
* `FOREIGN DEFINITION MODULE` syntax for interfacing to C

## What is New?

### Fixed Width Whole Number Types

* `CARDINAL16`, `CARDINAL32`, `CARDINAL64`
* `INTEGER16`, `INTEGER32`, `INTEGER64`

where

* `SHORTCARD` -> `CARDINAL16`, `CARDINAL`/`LONGCARD` -> `CARDINAL32`
* `SHORTINT` -> `INTEGER16`, `INTEGER`/`LONGINT` -> `INTEGER32`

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

### Maintenance

* many inconsistencies and bugs have been fixed
* for details see the change log at [CHANGES.md](./ver2610/CHANGES.md)

### Utilities

* Modula-2 Template Engine (m2te)
* SyntaxViz, creats syntax diagrams from EBNF
* Formatter, a source code formatting utility
* a conversion utility to convert source files containing removed syntax


\[END OF FILE\]
