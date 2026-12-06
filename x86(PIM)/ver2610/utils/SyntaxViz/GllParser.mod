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

IMPLEMENTATION MODULE GllParser;

FROM SYSTEM IMPORT TSIZE;
FROM Storage IMPORT ALLOCATE, DEALLOCATE;
FROM Strings IMPORT Assign, Append, Length, StrEq;
FROM GllLexer IMPORT
  Lexer, Status, Context, Token,
  OpenFile, OpenString, lookaheadSym, consumeSym,
  GetLexeme, GetPos, Close;
IMPORT GllLexer;
IMPORT EbnfAst;

CONST
  NUL = CHR(0);
  TAB = CHR(9);
  LF  = CHR(10);
  FF  = CHR(12);
  CR  = CHR(13);

  MaxIdentLen      = 63;
  MaxLexemeLen     = 127;
  MaxReservedWords = 250;
  MaxRules         = 1000;
  MaxFragDepth     = 32;

TYPE
  IdentStr = ARRAY [0..MaxIdentLen] OF CHAR;
  LexStr   = ARRAY [0..MaxLexemeLen] OF CHAR;

  RuleEntry =
    RECORD
      name      : IdentStr;
      node      : EbnfAst.Node;
      isFrag    : BOOLEAN;
      expanding : BOOLEAN;
    END;

  ParserState =
    RECORD
      lex        : Lexer;
      flags      : Flags;
      grammar    : EbnfAst.Node;
      hasError   : BOOLEAN;
      info       : StatusInfo;

      resWords   : ARRAY [0..MaxReservedWords-1] OF IdentStr;
      resCount   : CARDINAL;

      rules      : ARRAY [0..MaxRules-1] OF RuleEntry;
      ruleCount  : CARDINAL;
    END;

(* --- Classification Helpers --- *)

PROCEDURE IsAllUpper ( s : ARRAY OF CHAR ) : BOOLEAN;
VAR
  i        : CARDINAL;
  hasAlpha : BOOLEAN;
BEGIN
  i := 0;
  hasAlpha := FALSE;
  WHILE (i <= HIGH(s)) AND (s[i] # NUL) DO
    IF (s[i] >= 'a') AND (s[i] <= 'z') THEN
      RETURN FALSE;
    ELSIF (s[i] >= 'A') AND (s[i] <= 'Z') THEN
      hasAlpha := TRUE;
    END;
    INC(i);
  END;
  RETURN hasAlpha;
END IsAllUpper;

PROCEDURE IsUpperStart ( s : ARRAY OF CHAR ) : BOOLEAN;
BEGIN
  RETURN (s[0] >= 'A') AND (s[0] <= 'Z');
END IsUpperStart;

PROCEDURE IsReservedWord ( VAR p : ParserState; name : ARRAY OF CHAR ) : BOOLEAN;
VAR
  i : CARDINAL;
BEGIN
  IF p.resCount = 0 THEN
    RETURN FALSE;
  END;
  FOR i := 0 TO p.resCount - 1 DO
    IF StrEq(p.resWords[i], name) THEN
      RETURN TRUE;
    END;
  END;
  RETURN FALSE;
END IsReservedWord;

PROCEDURE ClassifyIdentifier
  ( VAR p    : ParserState;
    name     : ARRAY OF CHAR;
    VAR kind : EbnfAst.SymbolKind );
BEGIN
  IF IsReservedWord(p, name) THEN
    kind := EbnfAst.skResWord;
  ELSIF IsAllUpper(name) THEN
    kind := EbnfAst.skResIdent;
  ELSIF IsUpperStart(name) THEN
    kind := EbnfAst.skTerminal;
  ELSE
    kind := EbnfAst.skNonTerminal;
  END;
END ClassifyIdentifier;

PROCEDURE ClassifyLiteral
  ( text     : ARRAY OF CHAR;
    VAR kind : EbnfAst.SymbolKind );
BEGIN
  IF Length(text) <= 1 THEN
    kind := EbnfAst.skCharToken;
  ELSE
    kind := EbnfAst.skOpToken;
  END;
END ClassifyLiteral;

(* --- Error Reporting --- *)

PROCEDURE SetError
  ( VAR p  : ParserState;
    st     : Status;
    ctx    : Context;
    msg    : ARRAY OF CHAR );
BEGIN
  IF NOT p.hasError THEN
    p.hasError := TRUE;
    p.info.status := st;
    GetPos(p.lex, ctx, p.info.line, p.info.column);
    Assign(p.info.message, msg);
  END;
END SetError;

PROCEDURE Expect ( VAR p : ParserState; expected : Token; msg : ARRAY OF CHAR ) : BOOLEAN;
BEGIN
  IF p.hasError THEN
    RETURN FALSE;
  END;
  IF lookaheadSym(p.lex) = expected THEN
    IF consumeSym(p.lex) = tkError THEN
      SetError(p, psSyntaxError, ConsumedSym, "Lexical error");
      RETURN FALSE;
    END;
    RETURN TRUE;
  ELSE
    SetError(p, psSyntaxError, LookaheadSym, msg);
    RETURN FALSE;
  END;
END Expect;

(* --- Rule Table & AST Cloning --- *)

PROCEDURE FindRuleIndex ( VAR p : ParserState; name : ARRAY OF CHAR ) : INTEGER;
VAR
  i : CARDINAL;
BEGIN
  IF p.ruleCount = 0 THEN
    RETURN -1;
  END;
  FOR i := 0 TO p.ruleCount - 1 DO
    IF StrEq(p.rules[i].name, name) THEN
      RETURN VAL(INTEGER, i);
    END;
  END;
  RETURN -1;
END FindRuleIndex;

PROCEDURE RegisterRule
  ( VAR p    : ParserState;
    name     : ARRAY OF CHAR;
    node     : EbnfAst.Node;
    isFrag   : BOOLEAN ) : BOOLEAN;
BEGIN
  IF FindRuleIndex(p, name) >= 0 THEN
    SetError(p, psDuplicateRule, ConsumedSym, "Duplicate rule definition");
    RETURN FALSE;
  END;
  IF p.ruleCount >= MaxRules THEN
    SetError(p, psOutOfMemory, ConsumedSym, "Maximum rule count exceeded");
    RETURN FALSE;
  END;
  Assign(p.rules[p.ruleCount].name, name);
  p.rules[p.ruleCount].node := node;
  p.rules[p.ruleCount].isFrag := isFrag;
  p.rules[p.ruleCount].expanding := FALSE;
  INC(p.ruleCount);
  RETURN TRUE;
END RegisterRule;

PROCEDURE CloneNode ( n : EbnfAst.Node ) : EbnfAst.Node;
VAR
  res, child : EbnfAst.Node;
  kind       : EbnfAst.NodeKind;
  name, low  : LexStr;
  count, i   : CARDINAL;
BEGIN
  IF n = NIL THEN
    RETURN NIL;
  END;

  kind := EbnfAst.KindOf(n);
  CASE kind OF
    EbnfAst.nkBypass :
      RETURN EbnfAst.NewBypass(); |

    EbnfAst.nkSymbol :
      EbnfAst.GetName(n, name);
      RETURN EbnfAst.NewSymbol(EbnfAst.GetSymbolKind(n), name); |

    EbnfAst.nkRange :
      EbnfAst.GetName(EbnfAst.FirstChild(n), low);
      EbnfAst.GetName(EbnfAst.SecondChild(n), name);
      RETURN EbnfAst.NewRange(low, name); |

    EbnfAst.nkOpt :
      RETURN EbnfAst.NewOpt(CloneNode(EbnfAst.FirstChild(n)), FALSE); |

    EbnfAst.nkOptX :
      RETURN EbnfAst.NewOpt(CloneNode(EbnfAst.FirstChild(n)), TRUE); |

    EbnfAst.nkLoop :
      RETURN EbnfAst.NewLoop(
        CloneNode(EbnfAst.FirstChild(n)),
        CloneNode(EbnfAst.SecondChild(n))); |

    EbnfAst.nkLine,
    EbnfAst.nkStack,
    EbnfAst.nkOr,
    EbnfAst.nkHorizOr :
      IF kind = EbnfAst.nkLine THEN
        res := EbnfAst.NewLine();
      ELSIF kind = EbnfAst.nkStack THEN
        res := EbnfAst.NewStack();
      ELSIF kind = EbnfAst.nkHorizOr THEN
        res := EbnfAst.NewOr(TRUE);
      ELSE
        res := EbnfAst.NewOr(FALSE);
      END;
      count := EbnfAst.ChildCount(n);
      IF count > 0 THEN
        FOR i := 0 TO count - 1 DO
          child := CloneNode(EbnfAst.ChildAt(n, i));
          EbnfAst.AppendChild(res, child);
        END;
      END;
      RETURN res;
  ELSE
    RETURN NIL;
  END;
END CloneNode;

(* --- AST Structural Equality & Horizontal-Or Helper --- *)

PROCEDURE NodesEqual ( a, b : EbnfAst.Node ) : BOOLEAN;
VAR
  ka, kb : EbnfAst.NodeKind;
  na, nb : LexStr;
  ca, cb : CARDINAL;
  i      : CARDINAL;
BEGIN
  IF (a = NIL) AND (b = NIL) THEN
    RETURN TRUE;
  ELSIF (a = NIL) OR (b = NIL) THEN
    RETURN FALSE;
  END;

  ka := EbnfAst.KindOf(a);
  kb := EbnfAst.KindOf(b);
  IF ka # kb THEN
    RETURN FALSE;
  END;

  CASE ka OF
    EbnfAst.nkBypass :
      RETURN TRUE;
  | EbnfAst.nkSymbol :
      IF EbnfAst.GetSymbolKind(a) # EbnfAst.GetSymbolKind(b) THEN
        RETURN FALSE;
      END;
      EbnfAst.GetName(a, na);
      EbnfAst.GetName(b, nb);
      RETURN StrEq(na, nb);
  | EbnfAst.nkRange :
      RETURN NodesEqual(EbnfAst.FirstChild(a), EbnfAst.FirstChild(b)) AND
             NodesEqual(EbnfAst.SecondChild(a), EbnfAst.SecondChild(b));
  | EbnfAst.nkOpt,
    EbnfAst.nkOptX :
      RETURN NodesEqual(EbnfAst.FirstChild(a), EbnfAst.FirstChild(b));
  | EbnfAst.nkLoop :
      RETURN NodesEqual(EbnfAst.FirstChild(a), EbnfAst.FirstChild(b)) AND
             NodesEqual(EbnfAst.SecondChild(a), EbnfAst.SecondChild(b));
  | EbnfAst.nkLine,
    EbnfAst.nkStack,
    EbnfAst.nkOr,
    EbnfAst.nkHorizOr :
      ca := EbnfAst.ChildCount(a);
      cb := EbnfAst.ChildCount(b);
      IF ca # cb THEN
        RETURN FALSE;
      END;
      IF ca > 0 THEN
        FOR i := 0 TO ca - 1 DO
          IF NOT NodesEqual(EbnfAst.ChildAt(a, i), EbnfAst.ChildAt(b, i)) THEN
            RETURN FALSE;
          END;
        END;
      END;
      RETURN TRUE;
  ELSE
    RETURN FALSE;
  END;
END NodesEqual;

PROCEDURE IsAtomicLeaf ( n : EbnfAst.Node ) : BOOLEAN;
VAR
  k : EbnfAst.NodeKind;
BEGIN
  IF n = NIL THEN
    RETURN FALSE;
  END;
  k := EbnfAst.KindOf(n);
  RETURN (k = EbnfAst.nkSymbol) OR (k = EbnfAst.nkRange) OR (k = EbnfAst.nkBypass);
END IsAtomicLeaf;

PROCEDURE ShouldBeHorizOr
  ( VAR p      : ParserState;
    branches   : ARRAY OF EbnfAst.Node;
    count      : CARDINAL;
    forceHoriz : BOOLEAN;
    forceVert  : BOOLEAN ) : BOOLEAN;
VAR
  i : CARDINAL;
BEGIN
  IF forceVert THEN
    RETURN FALSE;
  ELSIF forceHoriz THEN
    RETURN TRUE;
  ELSIF (NOT p.flags.autoHorizOr) OR (count < p.flags.horizThreshold) THEN
    RETURN FALSE;
  END;
  FOR i := 0 TO count - 1 DO
    IF NOT IsAtomicLeaf(branches[i]) THEN
      RETURN FALSE;
    END;
  END;
  RETURN TRUE;
END ShouldBeHorizOr;

(* --- Recursive-Descent EBNF Expression Parser --- *)

PROCEDURE ParseAlt ( VAR p : ParserState ) : EbnfAst.Node;
FORWARD;

PROCEDURE ParseAtom ( VAR p : ParserState ) : EbnfAst.Node;
VAR
  tok        : Token;
  lex1, lex2 : LexStr;
  symKind    : EbnfAst.SymbolKind;
  inner      : EbnfAst.Node;
BEGIN
  IF p.hasError THEN
    RETURN NIL;
  END;

  tok := lookaheadSym(p.lex);
  CASE tok OF
    tkIdent :
      IF consumeSym(p.lex) = tkError THEN
        SetError(p, psSyntaxError, ConsumedSym, "Lexical error");
        RETURN NIL;
      END;
      GetLexeme(p.lex, ConsumedSym, lex1);
      ClassifyIdentifier(p, lex1, symKind);
      RETURN EbnfAst.NewSymbol(symKind, lex1);
  | tkFragIdent :
      IF consumeSym(p.lex) = tkError THEN
        SetError(p, psSyntaxError, ConsumedSym, "Lexical error");
        RETURN NIL;
      END;
      GetLexeme(p.lex, ConsumedSym, lex1);
      RETURN EbnfAst.NewSymbol(EbnfAst.skNonTerminal, lex1);
  | tkString, tkCharCode :
      IF consumeSym(p.lex) = tkError THEN
        SetError(p, psSyntaxError, ConsumedSym, "Lexical error");
        RETURN NIL;
      END;
      GetLexeme(p.lex, ConsumedSym, lex1);
      IF lookaheadSym(p.lex) = tkDotDot THEN
        IF consumeSym(p.lex) = tkError THEN
          SetError(p, psSyntaxError, ConsumedSym, "Lexical error");
          RETURN NIL;
        END;
        IF (lookaheadSym(p.lex) # tkString) AND (lookaheadSym(p.lex) # tkCharCode) THEN
          SetError(p, psSyntaxError, LookaheadSym, "Expected range upper bound");
          RETURN NIL;
        END;
        IF consumeSym(p.lex) = tkError THEN
          SetError(p, psSyntaxError, ConsumedSym, "Lexical error");
          RETURN NIL;
        END;
        GetLexeme(p.lex, ConsumedSym, lex2);
        RETURN EbnfAst.NewRange(lex1, lex2);
      ELSE
        ClassifyLiteral(lex1, symKind);
        RETURN EbnfAst.NewSymbol(symKind, lex1);
      END;
  | tkLParen :
      IF consumeSym(p.lex) = tkError THEN
        SetError(p, psSyntaxError, ConsumedSym, "Lexical error");
        RETURN NIL;
      END;
      inner := ParseAlt(p);
      IF NOT Expect(p, tkRParen, "Expected ')'") THEN
        EbnfAst.Dispose(inner);
        RETURN NIL;
      END;
      RETURN inner;
  ELSE
    SetError(p, psSyntaxError, LookaheadSym, "Unexpected token in EBNF expression");
    RETURN NIL;
  END;
END ParseAtom;

PROCEDURE ParseFactor ( VAR p : ParserState ) : EbnfAst.Node;
VAR
  atom : EbnfAst.Node;
  tok  : Token;
BEGIN
  atom := ParseAtom(p);
  IF p.hasError OR (atom = NIL) THEN
    RETURN NIL;
  END;

  tok := lookaheadSym(p.lex);
  IF tok = tkOpt THEN
    IF consumeSym(p.lex) = tkError THEN
      SetError(p, psSyntaxError, ConsumedSym, "Lexical error");
    END;
    RETURN EbnfAst.NewOpt(atom, TRUE);
  ELSIF tok = tkStar THEN
    IF consumeSym(p.lex) = tkError THEN
      SetError(p, psSyntaxError, ConsumedSym, "Lexical error");
    END;
    RETURN EbnfAst.NewLoop(EbnfAst.NewBypass(), atom);
  ELSIF tok = tkPlus THEN
    IF consumeSym(p.lex) = tkError THEN
      SetError(p, psSyntaxError, ConsumedSym, "Lexical error");
    END;
    RETURN EbnfAst.NewLoop(atom, EbnfAst.NewBypass());
  ELSE
    RETURN atom;
  END;
END ParseFactor;

CONST
  MaxSeqItems    = 128;
  MaxAltBranches = 128;
  MaxStackRows   = 32;

PROCEDURE CanStartFactor ( tok : Token ) : BOOLEAN;
BEGIN
  RETURN (tok = tkIdent) OR (tok = tkFragIdent) OR
         (tok = tkString) OR (tok = tkCharCode) OR (tok = tkLParen);
END CanStartFactor;

PROCEDURE TryFoldLoop
  ( prev : EbnfAst.Node;
    curr : EbnfAst.Node ) : EbnfAst.Node;
VAR
  back, sep, body : EbnfAst.Node;
BEGIN
  IF (prev = NIL) OR (curr = NIL) OR (EbnfAst.KindOf(curr) # EbnfAst.nkLoop) THEN
    RETURN NIL;
  END;
  IF EbnfAst.KindOf(EbnfAst.FirstChild(curr)) # EbnfAst.nkBypass THEN
    RETURN NIL;
  END;
  back := EbnfAst.SecondChild(curr);
  IF (back = NIL) OR (EbnfAst.KindOf(back) # EbnfAst.nkLine) THEN
    RETURN NIL;
  END;
  IF EbnfAst.ChildCount(back) # 2 THEN
    RETURN NIL;
  END;
  sep  := EbnfAst.ChildAt(back, 0);
  body := EbnfAst.ChildAt(back, 1);
  IF NodesEqual(prev, body) THEN
    RETURN EbnfAst.NewLoop(prev, sep);
  END;
  RETURN NIL;
END TryFoldLoop;

PROCEDURE ParseSeq ( VAR p : ParserState ) : EbnfAst.Node;
VAR
  items  : ARRAY [0..MaxSeqItems-1] OF EbnfAst.Node;
  count  : CARDINAL;
  f, lpd : EbnfAst.Node;
  line   : EbnfAst.Node;
  i      : CARDINAL;
BEGIN
  count := 0;
  WHILE (NOT p.hasError) AND CanStartFactor(lookaheadSym(p.lex)) DO
    f := ParseFactor(p);
    IF p.hasError OR (f = NIL) THEN
      RETURN NIL;
    END;
    IF p.flags.foldLoops AND (count > 0) THEN
      lpd := TryFoldLoop(items[count - 1], f);
      IF lpd # NIL THEN
        items[count - 1] := lpd;
        f := NIL;
      END;
    END;
    IF f # NIL THEN
      IF count >= MaxSeqItems THEN
        SetError(p, psOutOfMemory, ConsumedSym, "Sequence too long");
        RETURN NIL;
      END;
      items[count] := f;
      INC(count);
    END;
  END;

  IF count = 0 THEN
    RETURN EbnfAst.NewBypass();
  ELSIF count = 1 THEN
    RETURN items[0];
  ELSE
    line := EbnfAst.NewLine();
    FOR i := 0 TO count - 1 DO
      EbnfAst.AppendChild(line, items[i]);
    END;
    RETURN line;
  END;
END ParseSeq;

PROCEDURE ParseAlt ( VAR p : ParserState ) : EbnfAst.Node;
VAR
  branches   : ARRAY [0..MaxAltBranches-1] OF EbnfAst.Node;
  count, i   : CARDINAL;
  forceHoriz : BOOLEAN;
  forceVert  : BOOLEAN;
  orNode     : EbnfAst.Node;
BEGIN
  forceHoriz := FALSE;
  forceVert  := FALSE;
  IF lookaheadSym(p.lex) = tkPragmaHoriz THEN
    forceHoriz := TRUE;
    IF consumeSym(p.lex) = tkError THEN
      SetError(p, psSyntaxError, ConsumedSym, "Lexical error");
      RETURN NIL;
    END;
  ELSIF lookaheadSym(p.lex) = tkPragmaVert THEN
    forceVert := TRUE;
    IF consumeSym(p.lex) = tkError THEN
      SetError(p, psSyntaxError, ConsumedSym, "Lexical error");
      RETURN NIL;
    END;
  END;

  count := 0;
  branches[count] := ParseSeq(p);
  INC(count);

  WHILE (NOT p.hasError) AND (lookaheadSym(p.lex) = tkBar) DO
    IF consumeSym(p.lex) = tkError THEN
      SetError(p, psSyntaxError, ConsumedSym, "Lexical error");
      RETURN NIL;
    END;
    IF count >= MaxAltBranches THEN
      SetError(p, psOutOfMemory, ConsumedSym, "Too many alternatives");
      RETURN NIL;
    END;
    branches[count] := ParseSeq(p);
    INC(count);
  END;

  IF p.hasError THEN
    RETURN NIL;
  ELSIF count = 1 THEN
    RETURN branches[0];
  ELSE
    orNode := EbnfAst.NewOr(
      ShouldBeHorizOr(p, branches, count, forceHoriz, forceVert));
    FOR i := 0 TO count - 1 DO
      EbnfAst.AppendChild(orNode, branches[i]);
    END;
    RETURN orNode;
  END;
END ParseAlt;

PROCEDURE ParseRuleBody ( VAR p : ParserState ) : EbnfAst.Node;
VAR
  rows     : ARRAY [0..MaxStackRows-1] OF EbnfAst.Node;
  count, i : CARDINAL;
  stack    : EbnfAst.Node;
BEGIN
  count := 0;
  rows[count] := ParseAlt(p);
  INC(count);

  WHILE (NOT p.hasError) AND (lookaheadSym(p.lex) = tkPragmaWrap) DO
    IF consumeSym(p.lex) = tkError THEN
      SetError(p, psSyntaxError, ConsumedSym, "Lexical error");
      RETURN NIL;
    END;
    IF count >= MaxStackRows THEN
      SetError(p, psOutOfMemory, ConsumedSym, "Too many wrapped rows");
      RETURN NIL;
    END;
    rows[count] := ParseAlt(p);
    INC(count);
  END;

  IF p.hasError THEN
    RETURN NIL;
  ELSIF count = 1 THEN
    RETURN rows[0];
  ELSE
    stack := EbnfAst.NewStack();
    FOR i := 0 TO count - 1 DO
      EbnfAst.AppendChild(stack, rows[i]);
    END;
    RETURN stack;
  END;
END ParseRuleBody;

CONST
  MaxAliasTargets = 32;
  DefaultHorizMin = 4;

PROCEDURE ExpandNode
  ( VAR p : ParserState;
    n     : EbnfAst.Node;
    depth : CARDINAL ) : EbnfAst.Node;
VAR
  kind       : EbnfAst.NodeKind;
  name       : IdentStr;
  idx        : INTEGER;
  count, i   : CARDINAL;
  res, child : EbnfAst.Node;
BEGIN
  IF (n = NIL) OR p.hasError THEN
    RETURN n;
  END;
  IF depth > MaxFragDepth THEN
    SetError(p, psCyclicFragment, ConsumedSym, "Cyclic fragment reference");
    RETURN n;
  END;

  kind := EbnfAst.KindOf(n);
  CASE kind OF
    EbnfAst.nkSymbol :
      IF p.flags.expandFrags AND
         (EbnfAst.GetSymbolKind(n) = EbnfAst.skNonTerminal) THEN
        EbnfAst.GetName(n, name);
        idx := FindRuleIndex(p, name);
        IF (idx >= 0) AND p.rules[idx].isFrag THEN
          IF p.rules[idx].expanding THEN
            SetError(p, psCyclicFragment, ConsumedSym, "Cyclic fragment expansion");
            RETURN n;
          END;
          p.rules[idx].expanding := TRUE;
          res := ExpandNode(p, CloneNode(p.rules[idx].node), depth + 1);
          p.rules[idx].expanding := FALSE;
          EbnfAst.Dispose(n);
          RETURN res;
        END;
      END;
      RETURN n;
  | EbnfAst.nkOpt,
    EbnfAst.nkOptX :
      res := EbnfAst.NewOpt(
        ExpandNode(p, CloneNode(EbnfAst.FirstChild(n)), depth),
        kind = EbnfAst.nkOptX);
      EbnfAst.Dispose(n);
      RETURN res;
  | EbnfAst.nkLoop :
      res := EbnfAst.NewLoop(
        ExpandNode(p, CloneNode(EbnfAst.FirstChild(n)), depth),
        ExpandNode(p, CloneNode(EbnfAst.SecondChild(n)), depth));
      EbnfAst.Dispose(n);
      RETURN res;
  | EbnfAst.nkLine,
    EbnfAst.nkStack,
    EbnfAst.nkOr,
    EbnfAst.nkHorizOr :
      IF kind = EbnfAst.nkLine THEN
        res := EbnfAst.NewLine();
      ELSIF kind = EbnfAst.nkStack THEN
        res := EbnfAst.NewStack();
      ELSIF kind = EbnfAst.nkHorizOr THEN
        res := EbnfAst.NewOr(TRUE);
      ELSE
        res := EbnfAst.NewOr(FALSE);
      END;
      count := EbnfAst.ChildCount(n);
      IF count > 0 THEN
        FOR i := 0 TO count - 1 DO
          child := ExpandNode(p, CloneNode(EbnfAst.ChildAt(n, i)), depth);
          EbnfAst.AppendChild(res, child);
        END;
      END;
      EbnfAst.Dispose(n);
      RETURN res;
  ELSE
    RETURN n;
  END;
END ExpandNode;

PROCEDURE ParseReserved ( VAR p : ParserState );
VAR
  lex : IdentStr;
BEGIN
  IF NOT Expect(p, tkKwReserved, "Expected 'reserved'") THEN
    RETURN;
  END;
  LOOP
    IF NOT Expect(p, tkIdent, "Expected reserved word identifier") THEN
      RETURN;
    END;
    GetLexeme(p.lex, ConsumedSym, lex);
    IF p.resCount >= MaxReservedWords THEN
      SetError(p, psOutOfMemory, ConsumedSym, "Too many reserved words");
      RETURN;
    END;
    Assign(p.resWords[p.resCount], lex);
    INC(p.resCount);

    IF lookaheadSym(p.lex) = tkComma THEN
      IF consumeSym(p.lex) = tkError THEN
        SetError(p, psSyntaxError, ConsumedSym, "Lexical error");
        RETURN;
      END;
    ELSE
      EXIT;
    END;
  END;
  IF NOT Expect(p, tkSemicolon, "Expected ';' after reserved list") THEN
    RETURN;
  END;
END ParseReserved;

PROCEDURE ParseAlias ( VAR p : ParserState );
VAR
  targets  : ARRAY [0..MaxAliasTargets-1] OF IdentStr;
  count, i : CARDINAL;
  rhs      : EbnfAst.Node;
  cloned   : EbnfAst.Node;
BEGIN
  IF NOT Expect(p, tkKwAlias, "Expected 'alias'") THEN
    RETURN;
  END;
  count := 0;
  LOOP
    IF NOT Expect(p, tkIdent, "Expected alias identifier") THEN
      RETURN;
    END;
    IF count >= MaxAliasTargets THEN
      SetError(p, psOutOfMemory, ConsumedSym, "Too many alias targets");
      RETURN;
    END;
    GetLexeme(p.lex, ConsumedSym, targets[count]);
    INC(count);

    IF lookaheadSym(p.lex) = tkComma THEN
      IF consumeSym(p.lex) = tkError THEN
        SetError(p, psSyntaxError, ConsumedSym, "Lexical error");
        RETURN;
      END;
    ELSE
      EXIT;
    END;
  END;

  IF NOT Expect(p, tkEqual, "Expected '=' in alias declaration") THEN
    RETURN;
  END;

  rhs := ParseRuleBody(p);
  IF p.hasError THEN
    RETURN;
  END;
  IF NOT Expect(p, tkSemicolon, "Expected ';' after alias declaration") THEN
    EbnfAst.Dispose(rhs);
    RETURN;
  END;

  FOR i := 0 TO count - 1 DO
    cloned := CloneNode(rhs);
    IF RegisterRule(p, targets[i], cloned, FALSE) THEN
      IF EbnfAst.AddProduction(p.grammar, targets[i], EbnfAst.RuleFlags{ EbnfAst.rfAlias }, cloned) = NIL THEN
        SetError(p, psOutOfMemory, ConsumedSym, "Failed to add alias production");
      END;
    END;
  END;
  EbnfAst.Dispose(rhs);
END ParseAlias;

PROCEDURE ParseProduction ( VAR p : ParserState );
VAR
  tok    : Token;
  name   : IdentStr;
  isFrag : BOOLEAN;
  body   : EbnfAst.Node;
  rflags : EbnfAst.RuleFlags;
BEGIN
  tok := lookaheadSym(p.lex);
  IF (tok # tkIdent) AND (tok # tkFragIdent) THEN
    SetError(p, psSyntaxError, LookaheadSym, "Expected rule identifier");
    RETURN;
  END;
  isFrag := (tok = tkFragIdent);
  IF consumeSym(p.lex) = tkError THEN
    SetError(p, psSyntaxError, ConsumedSym, "Lexical error");
    RETURN;
  END;
  GetLexeme(p.lex, ConsumedSym, name);

  IF NOT Expect(p, tkAssign, "Expected ':='") THEN
    RETURN;
  END;

  body := ParseRuleBody(p);
  IF p.hasError THEN
    RETURN;
  END;

  IF NOT Expect(p, tkSemicolon, "Expected ';'") THEN
    EbnfAst.Dispose(body);
    RETURN;
  END;

  IF RegisterRule(p, name, body, isFrag) THEN
    IF isFrag THEN
      rflags := EbnfAst.RuleFlags{ EbnfAst.rfFragment };
    ELSE
      rflags := EbnfAst.RuleFlags{};
    END;
    IF EbnfAst.AddProduction(p.grammar, name, rflags, body) = NIL THEN
      SetError(p, psOutOfMemory, ConsumedSym, "Failed to add production");
    END;
  END;
END ParseProduction;

PROCEDURE ParseGrammar ( VAR p : ParserState );
VAR
  gramName : IdentStr;
  tok      : Token;
  count, i : CARDINAL;
  prod     : EbnfAst.Node;
  expanded : EbnfAst.Node;
  rflags   : EbnfAst.RuleFlags;
BEGIN
  IF NOT Expect(p, tkKwGrammar, "Expected 'grammar' header") THEN
    RETURN;
  END;
  IF NOT Expect(p, tkIdent, "Expected grammar name") THEN
    RETURN;
  END;
  GetLexeme(p.lex, ConsumedSym, gramName);
  IF NOT Expect(p, tkSemicolon, "Expected ';' after grammar name") THEN
    RETURN;
  END;

  p.grammar := EbnfAst.NewGrammar(gramName);
  IF p.grammar = NIL THEN
    SetError(p, psOutOfMemory, ConsumedSym, "Failed to allocate grammar node");
    RETURN;
  END;

  WHILE (NOT p.hasError) AND (lookaheadSym(p.lex) # tkEof) DO
    tok := lookaheadSym(p.lex);
    CASE tok OF
      tkKwReserved :
        ParseReserved(p);
    | tkKwAlias :
        ParseAlias(p);
    | tkIdent, tkFragIdent :
        ParseProduction(p);
    ELSE
      SetError(p, psSyntaxError, LookaheadSym, "Expected rule, 'alias', or 'reserved'");
    END;
  END;

  IF (NOT p.hasError) AND p.flags.expandFrags THEN
    count := EbnfAst.ChildCount(p.grammar);
    IF count > 0 THEN
      FOR i := 0 TO count - 1 DO
        prod := EbnfAst.ChildAt(p.grammar, i);
        rflags := EbnfAst.GetFlags(prod);
        IF NOT (EbnfAst.rfFragment IN rflags) THEN
          expanded := ExpandNode(p, CloneNode(EbnfAst.FirstChild(prod)), 0);
          IF NOT p.hasError THEN
            EbnfAst.Dispose(EbnfAst.FirstChild(prod));
            EbnfAst.AppendChild(prod, expanded);
          END;
        END;
      END;
    END;
  END;
END ParseGrammar;

PROCEDURE GetDefaultFlags ( VAR flags : Flags );
BEGIN
  flags.expandFrags    := TRUE;
  flags.foldLoops      := TRUE;
  flags.autoHorizOr    := TRUE;
  flags.horizThreshold := DefaultHorizMin;
END GetDefaultFlags;

PROCEDURE RunParser
  ( lex      : Lexer;
    flags    : Flags;
    VAR ast  : EbnfAst.Node;
    VAR info : StatusInfo ) : BOOLEAN;
VAR
  p : ParserState;
BEGIN
  p.lex          := lex;
  p.flags        := flags;
  p.grammar      := NIL;
  p.hasError     := FALSE;
  p.info.status  := psSuccess;
  p.info.line    := 0;
  p.info.column  := 0;
  p.info.message[0] := NUL;
  p.resCount     := 0;
  p.ruleCount    := 0;

  ParseGrammar(p);
  Close(lex);

  info := p.info;
  IF p.hasError THEN
    EbnfAst.Dispose(p.grammar);
    ast := NIL;
    RETURN FALSE;
  ELSE
    ast := p.grammar;
    RETURN TRUE;
  END;
END RunParser;

PROCEDURE ParseFile
  ( fileName : ARRAY OF CHAR;
    flags    : Flags;
    VAR ast  : EbnfAst.Node;
    VAR info : StatusInfo ) : BOOLEAN;
VAR
  lex    : Lexer;
  lexSt  : GllLexer.Status;
BEGIN
  ast := NIL;
  IF NOT OpenFile(fileName, lex, lexSt) THEN
    info.line       := 0;
    info.column     := 0;
    info.message[0] := NUL;
    CASE lexSt OF
      GllLexer.stFileNotFound :
        info.status := psFileNotFound;
        Assign(info.message, "Cannot open grammar file");
    | GllLexer.stReadError :
        info.status := psReadError;
        Assign(info.message, "Error reading grammar file");
    | GllLexer.stEmptyInput :
        info.status := psEmptyInput;
        Assign(info.message, "Grammar file is empty");
    | GllLexer.stOutOfMemory :
        info.status := psOutOfMemory;
        Assign(info.message, "Out of memory reading grammar file");
    ELSE
      info.status := psReadError;
    END;
    RETURN FALSE;
  END;
  RETURN RunParser(lex, flags, ast, info);
END ParseFile;

PROCEDURE ParseString
  ( source   : ARRAY OF CHAR;
    flags    : Flags;
    VAR ast  : EbnfAst.Node;
    VAR info : StatusInfo ) : BOOLEAN;
VAR
  lex   : Lexer;
  lexSt : GllLexer.Status;
BEGIN
  ast := NIL;
  IF NOT OpenString(source, lex, lexSt) THEN
    info.line       := 0;
    info.column     := 0;
    info.message[0] := NUL;
    CASE lexSt OF
      GllLexer.stEmptyInput :
        info.status := psEmptyInput;
        Assign(info.message, "Grammar input string is empty");
    | GllLexer.stOutOfMemory :
        info.status := psOutOfMemory;
        Assign(info.message, "Out of memory");
    ELSE
      info.status := psReadError;
    END;
    RETURN FALSE;
  END;
  RETURN RunParser(lex, flags, ast, info);
END ParseString;

END GllParser.
