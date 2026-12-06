(*!m2pim+mocka*)

(* ------------------------------------------------------------------------ *
 * SyntaxViz Version 1.0                                                    *
 *                                                                          *
 * Tk Toolkit Application for EBNF Grammar Visualisation                    *
 *                                                                          *
 * Copyright (C) 2026 by Benjamin Kowarsch <trijezdci@github>               *
 *                                                                          *
 * License                                                                  *
 *   GNU General Public License Version 2 (GPL2)                            *
 *                                                                          *
 * Credit                                                                   *
 *   Renderer based on the SQLite bubble diagram generator tcl/tk script    *
 *                                                                          *
 * Output                                                                   *
 *   draws diagrams on Tk canvas                                            *
 *   writes postscript (.ps) file of the same name as the input file (.gll) *
 *                                                                          *
 * Usage                                                                    *
 *   $ SyntaxViz grammar-file.gll [production-name]                         *
 * ------------------------------------------------------------------------ *)

IMPLEMENTATION MODULE EbnfAst;

(* AST Library for GLL EBNF Grammars *)

FROM SYSTEM IMPORT TSIZE;
FROM Storage IMPORT ALLOCATE, DEALLOCATE;
FROM Strings IMPORT Assign, StrEq;

CONST
  NUL = CHR(0);
  TAB = CHR(9);
  LF  = CHR(10);
  FF  = CHR(12);
  CR  = CHR(13);

  MaxTextLen   = 512;
  InitChildCap = 8;
  MaxChildCap  = 4096;

TYPE
  TextStr = ARRAY [0..MaxTextLen-1] OF CHAR;

  ChildArrayPtr = POINTER TO ARRAY [0..MaxChildCap-1] OF Node;

  Node = POINTER TO NodeDesc;

  NodeDesc =
    RECORD
      kind       : NodeKind;
      symKind    : SymbolKind;
      flags      : RuleFlags;
      text       : TextStr;
      first      : Node;
      second     : Node;
      children   : ChildArrayPtr;
      childCount : CARDINAL;
      childCap   : CARDINAL;
    END;

(* --- Internal Helpers --- *)

PROCEDURE AllocNode ( k : NodeKind ) : Node;
VAR
  n : Node;
BEGIN
  ALLOCATE(n, TSIZE(NodeDesc));
  IF n # NIL THEN
    n^.kind       := k;
    n^.symKind    := skNonTerminal;
    n^.flags      := RuleFlags{};
    n^.text[0]    := NUL;
    n^.first      := NIL;
    n^.second     := NIL;
    n^.children   := NIL;
    n^.childCount := 0;
    n^.childCap   := 0;
  END;
  RETURN n;
END AllocNode;

(* --- Grammar & Production Constructors --- *)

PROCEDURE NewGrammar ( name : ARRAY OF CHAR ) : Node;
VAR
  n : Node;
BEGIN
  n := AllocNode(nkGrammar);
  IF n # NIL THEN
    Assign(n^.text, name);
  END;
  RETURN n;
END NewGrammar;

PROCEDURE AddProduction
  ( grammar  : Node;
    ruleName : ARRAY OF CHAR;
    flags    : RuleFlags;
    body     : Node ) : Node;
VAR
  prod : Node;
BEGIN
  IF (grammar = NIL) OR (grammar^.kind # nkGrammar) THEN
    RETURN NIL;
  END;
  prod := AllocNode(nkProduction);
  IF prod = NIL THEN
    RETURN NIL;
  END;
  Assign(prod^.text, ruleName);
  prod^.flags := flags;
  prod^.first := body;
  AppendChild(grammar, prod);
  RETURN prod;
END AddProduction;

(* --- Combinator Constructors --- *)

PROCEDURE NewLine () : Node;
BEGIN
  RETURN AllocNode(nkLine);
END NewLine;

PROCEDURE NewStack () : Node;
BEGIN
  RETURN AllocNode(nkStack);
END NewStack;

PROCEDURE NewOr ( horizontal : BOOLEAN ) : Node;
BEGIN
  IF horizontal THEN
    RETURN AllocNode(nkHorizOr);
  ELSE
    RETURN AllocNode(nkOr);
  END;
END NewOr;

PROCEDURE AppendChild ( parent, child : Node );
VAR
  newCap : CARDINAL;
  newArr : ChildArrayPtr;
  i      : CARDINAL;
BEGIN
  IF (parent = NIL) OR (child = NIL) THEN
    RETURN;
  END;

  IF parent^.kind = nkProduction THEN
    parent^.first := child;
    RETURN;
  END;

  IF parent^.children = NIL THEN
    parent^.childCap := InitChildCap;
    ALLOCATE(parent^.children, parent^.childCap * TSIZE(Node));
    IF parent^.children = NIL THEN
      parent^.childCap := 0;
      RETURN;
    END;
  ELSIF parent^.childCount >= parent^.childCap THEN
    IF parent^.childCap >= MaxChildCap THEN
      RETURN;
    END;
    newCap := parent^.childCap * 2;
    IF newCap > MaxChildCap THEN
      newCap := MaxChildCap;
    END;
    ALLOCATE(newArr, newCap * TSIZE(Node));
    IF newArr = NIL THEN
      RETURN;
    END;
    FOR i := 0 TO parent^.childCount - 1 DO
      newArr^[i] := parent^.children^[i];
    END;
    DEALLOCATE(parent^.children, parent^.childCap * TSIZE(Node));
    parent^.children := newArr;
    parent^.childCap := newCap;
  END;

  parent^.children^[parent^.childCount] := child;
  INC(parent^.childCount);
END AppendChild;

PROCEDURE NewOpt ( body : Node; onMainTrack : BOOLEAN ) : Node;
VAR
  n : Node;
BEGIN
  IF onMainTrack THEN
    n := AllocNode(nkOptX);
  ELSE
    n := AllocNode(nkOpt);
  END;
  IF n # NIL THEN
    n^.first := body;
  END;
  RETURN n;
END NewOpt;

PROCEDURE NewLoop ( forward, backward : Node ) : Node;
VAR
  n : Node;
BEGIN
  n := AllocNode(nkLoop);
  IF n # NIL THEN
    n^.first  := forward;
    n^.second := backward;
  END;
  RETURN n;
END NewLoop;

PROCEDURE NewRange ( low, high : ARRAY OF CHAR ) : Node;
VAR
  n : Node;
BEGIN
  n := AllocNode(nkRange);
  IF n # NIL THEN
    n^.first  := NewSymbol(skCharToken, low);
    n^.second := NewSymbol(skCharToken, high);
  END;
  RETURN n;
END NewRange;

PROCEDURE NewSymbol
  ( kind : SymbolKind;
    text : ARRAY OF CHAR ) : Node;
VAR
  n : Node;
BEGIN
  n := AllocNode(nkSymbol);
  IF n # NIL THEN
    n^.symKind := kind;
    Assign(n^.text, text);
  END;
  RETURN n;
END NewSymbol;

PROCEDURE NewBypass () : Node;
BEGIN
  RETURN AllocNode(nkBypass);
END NewBypass;

(* --- Query & Traversal --- *)

PROCEDURE KindOf ( n : Node ) : NodeKind;
BEGIN
  IF n = NIL THEN
    RETURN nkBypass;
  END;
  RETURN n^.kind;
END KindOf;

PROCEDURE GetName ( n : Node; VAR name : ARRAY OF CHAR );
BEGIN
  IF n = NIL THEN
    name[0] := NUL;
  ELSE
    Assign(name, n^.text);
  END;
END GetName;

PROCEDURE GetSymbolKind ( n : Node ) : SymbolKind;
BEGIN
  IF n = NIL THEN
    RETURN skNonTerminal;
  END;
  RETURN n^.symKind;
END GetSymbolKind;

PROCEDURE GetFlags ( n : Node ) : RuleFlags;
BEGIN
  IF n = NIL THEN
    RETURN RuleFlags{};
  END;
  RETURN n^.flags;
END GetFlags;

PROCEDURE SetFlags ( n : Node; flags : RuleFlags );
BEGIN
  IF n # NIL THEN
    n^.flags := flags;
  END;
END SetFlags;

PROCEDURE ChildCount ( n : Node ) : CARDINAL;
BEGIN
  IF n = NIL THEN
    RETURN 0;
  END;
  RETURN n^.childCount;
END ChildCount;

PROCEDURE ChildAt ( n : Node; index : CARDINAL ) : Node;
BEGIN
  IF (n = NIL) OR (n^.children = NIL) OR (index >= n^.childCount) THEN
    RETURN NIL;
  END;
  RETURN n^.children^[index];
END ChildAt;

PROCEDURE FirstChild ( n : Node ) : Node;
BEGIN
  IF n = NIL THEN
    RETURN NIL;
  END;
  RETURN n^.first;
END FirstChild;

PROCEDURE SecondChild ( n : Node ) : Node;
BEGIN
  IF n = NIL THEN
    RETURN NIL;
  END;
  RETURN n^.second;
END SecondChild;

PROCEDURE FindProduction
  ( grammar  : Node;
    ruleName : ARRAY OF CHAR ) : Node;
VAR
  i    : CARDINAL;
  prod : Node;
BEGIN
  IF (grammar = NIL) OR (grammar^.kind # nkGrammar) OR (grammar^.childCount = 0) THEN
    RETURN NIL;
  END;
  FOR i := 0 TO grammar^.childCount - 1 DO
    prod := grammar^.children^[i];
    IF (prod # NIL) AND StrEq(prod^.text, ruleName) THEN
      RETURN prod;
    END;
  END;
  RETURN NIL;
END FindProduction;

(* --- Memory Management --- *)

PROCEDURE Dispose ( VAR n : Node );
VAR
  i : CARDINAL;
BEGIN
  IF n = NIL THEN
    RETURN;
  END;

  IF n^.first # NIL THEN
    Dispose(n^.first);
  END;
  IF n^.second # NIL THEN
    Dispose(n^.second);
  END;

  IF n^.children # NIL THEN
    IF n^.childCount > 0 THEN
      FOR i := 0 TO n^.childCount - 1 DO
        Dispose(n^.children^[i]);
      END;
    END;
    DEALLOCATE(n^.children, n^.childCap * TSIZE(Node));
  END;

  DEALLOCATE(n, TSIZE(NodeDesc));
  n := NIL;
END Dispose;

END EbnfAst.
