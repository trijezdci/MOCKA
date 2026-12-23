Unqualified Module-Type Alias


1. Overview & Motivation

Following the Modula-2 R10 convention, when a module Foobar defines and exports a primary type carrying the exact same name as the module (TYPE Foobar;), any scope that imports Foobar (IMPORT Foobar;) may refer to that type directly by its unqualified name (Foobar) in addition to the qualified form (Foobar.Foobar).
modula2
DEFINITION MODULE Foobar;
  TYPE Foobar;
  PROCEDURE Init (VAR f : Foobar);
END Foobar.
Use code with caution.
modula2
MODULE Client;
  IMPORT Foobar;
  VAR
    a : Foobar;        (* unqualified module-type reference *)
    b : Foobar.Foobar; (* qualified form remains valid *)
BEGIN
  Foobar.Init (a);
  Foobar.Init (b);
END Client.
Use code with caution.
This rule is independent of the Shadow Symbol File facility (_Foobar_.sym), though the two complement each other directly: a client can write IMPORT Foobar; VAR f : Foobar; to stack-allocate an opaque type without repetitive Foobar.Foobar qualification.

2. Functional Design


2.1 Import-Time Detection

When IMPORT M; is processed in DfScopes (including transitive re-exports from R10 aggregator modules such as IMPORT PervasiveIO; where PervasiveIO declares IMPORT Foobar+;):
1. Look up M in M's exported object list (FindObject(modObj, modObj^.name, exportedObj)).
2. If exportedObj # NIL and exportedObj^.class = TypeObj, register exportedObj as an implicit unqualified type alias in the importing scope alongside modObj (ModuleObj).

2.2 Context-Sensitive Resolution

Because both the module Foobar (ModuleObj) and its primary type Foobar (TypeObj) share the same identifier in the importing scope, lookup resolves according to syntactic context:
• Type contexts (VAR declarations, formal parameter types, function return types, TYPE aliases, POINTER TO Foobar, ARRAY ... OF Foobar, SIZE(Foobar) / TSIZE(Foobar)): resolves to the exported TypeObj.
• Qualified designator contexts (Foobar.Init(...), Foobar.Const, Foobar.Foobar): resolves to the ModuleObj so normal qualified access continues to work unchanged.
• Explicit declarations / FROM ... IMPORT: An explicit local declaration (TYPE Foobar = ...) or explicit unqualified import (FROM Other IMPORT Foobar;) takes precedence over the implicit module-type alias without triggering a duplicate-identifier error.

3. Scope of Work & Affected Modules


Module	Planned Changes
DfScopes.mod
	Detect matching TypeObj on ModuleObj during EnterImport / Collect; allow ModuleObj and its same-named TypeObj to coexist cleanly in scope lookup.
PaDecls.mod / TrDesig.mod
	Ensure type-position identifier lookups prefer the TypeObj while qualified Ident.Selector lookups resolve through the ModuleObj.

3. Scope of Work & Affected ModulesExport to Sheets

4. Effort Estimation


Work Package	Est. Effort	Estimated LOC	Notes
1. Scope Entry & Context Lookup
	1–2 hrs	~40–70	Coexistence of ModuleObj + TypeObj in DfScopes, disambiguation in type vs. selector positions.
2. Verification Tests
	0.5–1 hr	~20–40	Direct IMPORT Foobar;, R10 re-export (IMPORT PervasiveIO;), qualified Foobar.Proc, and local shadowing.
Total
	1.5–3 hrs	~60–110 LOC	Roughly one focused afternoon session.

4. Effort EstimationExport to Sheets
