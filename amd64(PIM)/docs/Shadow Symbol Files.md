Shadow Symbol Files for Value-Allocated Opaque Types


1. Motivation & Overview

In classical Modula-2, opaque types declared in a DEFINITION MODULE (TYPE T;) are restricted to pointer-sized (ADDRESS) representations so that client modules can allocate variables without seeing the concrete definition in the IMPLEMENTATION MODULE. While this preserves strict information hiding and clean separate compilation, it forces heap allocation (NEW/DISPOSE) and pointer indirection for every instance.
Shadow Symbol Files (_<Name>_.sym) lift this restriction without introducing any new language syntax. When an IMPLEMENTATION MODULE defines the concrete layout of an opaque type, the compiler automatically generates a companion shadow definition module (_<Name>_.def) and compiles it into a shadow symbol file (_<Name>_.sym). When a client module allocates a variable of that opaque type on the stack (or queries its size), the compiler loads _<Name>_.sym on demand to obtain its concrete size and alignment while keeping its internal fields strictly inaccessible to the client.

2. Scope & Type-Module Restriction

To keep the design clean, deterministic, and unambiguous across separate compilation units, this feature is scoped to type modules—modules that export a single primary opaque type sharing the exact name of the module:
modula2
DEFINITION MODULE Foobar;
  TYPE Foobar;
  PROCEDURE Init (VAR f : Foobar);
END Foobar.
Use code with caution.
modula2
IMPLEMENTATION MODULE Foobar;
  TYPE Foobar = RECORD
    count : CARDINAL;
    flags : BITSET;
  END;
  ...
END Foobar.
Use code with caution.

Rules & Boundaries

• Eligibility: A module M qualifies if DEFINITION MODULE M declares TYPE M; as opaque and IMPLEMENTATION MODULE M provides a concrete type definition for M.
• Fallback Behavior: Modules with multiple opaque types or opaque types whose names differ from the module name do not generate shadow files and retain standard pointer-sized opaque semantics.
• Encapsulation Guarantee: Client modules may declare stack variables (VAR x : Foobar;), pass them by VAR or value, and apply SIZE/TSIZE, but field selection (x.count) and dereferencing (x^) remain illegal.

3. Functional Design Outline


Part 1 — Shadow Definition Module Emission (_<ModName>_.def)

• Trigger: During MockaComp.CompileImp, after Pass1 resolves the concrete type of CompUnitObject^.name against the opaque declaration imported from DEFINITION MODULE <ModName>.
• AST Serialization:
	• Emit _<ModName>_.def in the active library/output directory:modula2
DEFINITION MODULE _Foobar_;
TYPE _Foobar_ = RECORD
  count : CARDINAL;
  flags : BITSET;
END;
END _Foobar_.
Use code with caution.
	• Walk the concrete Type descriptor (RECORD, ARRAY, subranges, enumerations, SET, POINTER, basic types) to emit valid Modula-2 type syntax.
	• Collect and emit IMPORT clauses (and local helper types/constants if needed) for any external types referenced by fields or array bounds.
• Change Detection: Compare newly generated _<ModName>_.def content against any existing _<ModName>_.def on disk; rewrite only when layout changes so downstream timestamps remain stable across internal-only edits.

Part 2 — Automatic Shadow Symbol Compilation (_<ModName>_.sym)

• Trigger: Immediately after _<ModName>_.def is written (or updated) at the end of CompileImp.
• Compilation Mechanism:
	• Invoke symbol-file generation (-s _<ModName>_) automatically—either via a clean recursive driver call (SystemCommand) or an isolated compiler state pass—producing _<ModName>_.sym.
	• Ensure SuTokens / FileName accept leading underscores (_) in module identifiers.
• Build Integration: Because _<ModName>_.sym is produced as part of compiling <ModName>.mod, standard make rules and MockaMake require no extra manual build steps.

Part 3 — Client On-Demand Layout Resolution

• Trigger: When compiling a client module (PaDecls / DfScopes) that declares a variable, record field, array element, or value parameter of opaque type Foobar (where TypeObj^.name = DefiningScope^.name).
• Resolution Flow:
	1. Detect that Foobar's Type descriptor has class = ClassOPAQUE and no resolved concrete layout yet.
	2. Locate and read _Foobar_.sym via DfFiles (OpenLibraryFile with KindSymFile).
	3. Extract the single exported TypeObj (_Foobar_) and attach its concrete size, alignment, and layout descriptor to a shadow metadata field on Foobar's Type node—without changing Foobar's nominal ClassOPAQUE identity or exposing its field list in DfScopes.
	4. Use the resolved size and align during stack frame allocation (GetModuleFrameSize / AllocVar), SIZE/TSIZE evaluation, and aggregate copy operations (TrStmts).
• Diagnostics:
	• Emit a clear error if _Foobar_.sym cannot be found when a client attempts non-pointer value allocation of Foobar.
	• Emit a version/timestamp warning or error if _Foobar_.sym is older than Foobar.sym.

4. Scope of Work & Affected Compiler Modules


Module	Planned Changes
DfTable.def
	Add optional ShadowType : Type (or LayoutResolved : BOOLEAN) field on opaque Type descriptors.
PaDecls.mod
	Detect opaque-to-concrete resolution for CompUnitObject^.name during IMPLEMENTATION MODULE parsing; trigger shadow layout lookup when clients instantiate VAR x : Foobar.
MockaComp.mod
	Invoke shadow .def emitter and automatic -s _<ModName>_ compilation after CompileImp succeeds.
DfFiles.mod
	Support reading _<ModName>_.sym into an isolated shadow Type descriptor without polluting the client's visible symbol scope.
TrDesig.mod / TrStmts.mod
	Ensure ClassOPAQUE with resolved ShadowType uses concrete byte size/alignment for stack offsets, SIZE/TSIZE, and block moves while blocking .field and ^ access.

4. Scope of Work & Affected Compiler ModulesExport to Sheets

5. Effort Estimation


Work Package	Est. Effort	Estimated LOC	Notes
1. Shadow .def Generator
	3–5 hrs	~250–350	Type-tree pretty-printer, transitive IMPORT collection, content-diff write guard.
2. Auto-Compile Integration
	1–2 hrs	~60–100	Subprocess/isolated -s _<ModName>_ invocation, _ identifier verification.
3. Client Loader & Stack Allocation
	3–5 hrs	~220–320	On-demand _<Name>_.sym reader, ShadowType attachment, frame/copy sizing, diagnostics.
4. Test Suite & Edge Cases
	1–2 hrs	~120–180	Nested records/arrays, imported field types, encapsulation negative tests, stale .sym tests.
Total
	8–14 hrs	~650–950 LOC	Roughly 1–2 focused working days.

5. Effort EstimationExport to Sheets

6. Research & Evaluation Hooks

• Separate-Compilation Benchmark: Measure client rebuild cascades when private fields change (layout-preserving refactor vs. size-changing refactor) compared to C/C++ headers and traditional Modula-2 opaque pointers.
• Runtime & Memory Overhead Benchmark: Quantify heap allocation (NEW/DISPOSE) and pointer-chasing overhead eliminated by stack-allocated opaque records.
