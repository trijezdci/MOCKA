# Lomox — LOcal MOdule eXtractor

**Lomox** is a command-line utility for extracting local modules from legacy PIM Modula-2 source files into external private API library modules using MOCKA's `PRIVATE TO` syntax. 

## Usage

```sh
Lomox <filename.mod>
```

## What It Does

1. **Creates a Backup:** Saves an exact copy of the input file as `<filename.mod>.OLD` before making changes.
2. **Extracts Top-Level Local Modules:** For every top-level `MODULE L;` inside host module `M`, generates:
   * `DEFINITION MODULE L PRIVATE TO M;` in file `<M>.<L>.def`<br>
   containing exported declarations and procedure headers.
   * `IMPLEMENTATION MODULE L;` in file `<M>.<L>.mod`<br>
   containing non-exported declarations, procedure implementations, and module initialisation code.
3. **Hoists Shared Host Dependencies (`M0`):** If extracted local modules import unexported `CONST`, `TYPE`, `VAR`, or `PROCEDURE` declarations from the host module `M`, `Lomox` automatically extracts them along with transitive dependencies into a shared private base module with filenames `<M>0.def` and `<M>0.mod`.
4. **Rewrites the Host Module:** Updates `<filename.mod>` in place by removing extracted local modules and hoisted declarations while injecting the required `IMPORT` / `FROM ... IMPORT` statements.

### Nested Local Modules
Nested local modules inside an extracted module are preserved intact; `Lomox` may be run again on `<M>.<L>.mod` to extract the next level of local modules if any are present.

