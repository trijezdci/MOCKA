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

IMPLEMENTATION MODULE GllLexer;

(* Lexer for GLL EBNF Grammars *)

FROM SYSTEM IMPORT ADDRESS, BYTE, TSIZE;
FROM Storage IMPORT ALLOCATE, DEALLOCATE;
FROM ByteIO IMPORT File, OpenInput, Close, GetByte, Done;
FROM Strings IMPORT Assign, Length, StrEq;

CONST
  NUL = CHR(0);
  TAB = CHR(9);
  LF  = CHR(10);
  FF  = CHR(12);
  CR  = CHR(13);

  MaxLexemeLen = 127;
  InitBufCap   = 32768;
  BufferSize   = 1048576;

TYPE
  CharBufPtr = POINTER TO ARRAY [0..BufferSize-1] OF CHAR;
  LexemeBuf  = ARRAY [0..MaxLexemeLen] OF CHAR;

  Lexer = POINTER TO LexerDesc;

  LexerDesc =
    RECORD
      buf           : CharBufPtr;
      cap           : CARDINAL;
      len           : CARDINAL;
      pos           : CARDINAL;
      line          : CARDINAL;
      col           : CARDINAL;

      consumedTok   : Token;
      consumedLex   : LexemeBuf;
      consumedLine  : CARDINAL;
      consumedCol   : CARDINAL;

      lookaheadTok  : Token;
      lookaheadLex  : LexemeBuf;
      lookaheadLine : CARDINAL;
      lookaheadCol  : CARDINAL;
    END;

(* --- Character Classification Helpers --- *)

PROCEDURE IsSpace ( ch : CHAR ) : BOOLEAN;
BEGIN
  RETURN (ch = ' ') OR (ch = TAB) OR (ch = LF) OR (ch = FF) OR (ch = CR);
END IsSpace;

PROCEDURE IsAlpha ( ch : CHAR ) : BOOLEAN;
BEGIN
  RETURN ((ch >= 'a') AND (ch <= 'z')) OR
         ((ch >= 'A') AND (ch <= 'Z')) OR
         (ch = '_');
END IsAlpha;

PROCEDURE IsDigit ( ch : CHAR ) : BOOLEAN;
BEGIN
  RETURN (ch >= '0') AND (ch <= '9');
END IsDigit;

PROCEDURE IsHexDigit ( ch : CHAR ) : BOOLEAN;
BEGIN
  RETURN IsDigit(ch) OR
         ((ch >= 'a') AND (ch <= 'f')) OR
         ((ch >= 'A') AND (ch <= 'F'));
END IsHexDigit;

(* --- Buffer Cursor Helpers --- *)

PROCEDURE PeekChar ( lex : Lexer; offset : CARDINAL ) : CHAR;
BEGIN
  IF lex^.pos + offset < lex^.len THEN
    RETURN lex^.buf^[lex^.pos + offset];
  ELSE
    RETURN NUL;
  END;
END PeekChar;

PROCEDURE AdvanceChar ( lex : Lexer );
VAR
  ch : CHAR;
BEGIN
  IF lex^.pos < lex^.len THEN
    ch := lex^.buf^[lex^.pos];
    INC(lex^.pos);
    IF ch = LF THEN
      INC(lex^.line);
      lex^.col := 1;
    ELSIF ch # CR THEN
      INC(lex^.col);
    END;
  END;
END AdvanceChar;

PROCEDURE AppendLexChar
  ( VAR buf : LexemeBuf;
    VAR idx : CARDINAL;
    ch      : CHAR );
BEGIN
  IF idx < MaxLexemeLen THEN
    buf[idx] := ch;
    INC(idx);
    buf[idx] := NUL;
  END;
END AppendLexChar;

(* --- Comments & Layout Pragmas --- *)

PROCEDURE ScanComment ( lex : Lexer; VAR tok : Token ) : BOOLEAN;
VAR
  inner : ARRAY [0..63] OF CHAR;
  idx   : CARDINAL;
  ch    : CHAR;
BEGIN
  AdvanceChar(lex);
  AdvanceChar(lex);

  WHILE (lex^.pos < lex^.len) AND IsSpace(PeekChar(lex, 0)) DO
    AdvanceChar(lex);
  END;

  idx := 0;
  WHILE lex^.pos < lex^.len DO
    ch := PeekChar(lex, 0);
    IF (ch = '*') AND (PeekChar(lex, 1) = '/') THEN
      AdvanceChar(lex);
      AdvanceChar(lex);
      inner[idx] := NUL;
      IF StrEq(inner, "wrap") THEN
        tok := tkPragmaWrap;
        RETURN TRUE;
      ELSIF StrEq(inner, "horiz") THEN
        tok := tkPragmaHoriz;
        RETURN TRUE;
      ELSIF StrEq(inner, "vert") THEN
        tok := tkPragmaVert;
        RETURN TRUE;
      ELSE
        RETURN FALSE;
      END;
    END;

    IF (NOT IsSpace(ch)) AND (idx < 63) THEN
      inner[idx] := ch;
      INC(idx);
    ELSIF IsSpace(ch) AND (idx > 0) AND (idx < 63) THEN
      inner[idx] := ' ';
      INC(idx);
    END;
    AdvanceChar(lex);
  END;

  tok := tkError;
  RETURN TRUE;
END ScanComment;

(* --- Core Tokenizer --- *)

PROCEDURE ScanNext ( lex : Lexer );
VAR
  ch, quote : CHAR;
  idx       : CARDINAL;
  tok       : Token;
BEGIN
  lex^.lookaheadLex[0] := NUL;

  LOOP
    WHILE (lex^.pos < lex^.len) AND IsSpace(PeekChar(lex, 0)) DO
      AdvanceChar(lex);
    END;

    lex^.lookaheadLine := lex^.line;
    lex^.lookaheadCol  := lex^.col;

    IF lex^.pos >= lex^.len THEN
      lex^.lookaheadTok := tkEof;
      RETURN;
    END;

    ch := PeekChar(lex, 0);

    IF (ch = '/') AND (PeekChar(lex, 1) = '*') THEN
      IF ScanComment(lex, tok) THEN
        lex^.lookaheadTok := tok;
        RETURN;
      END;
    ELSE
      EXIT;
    END;
  END;

  idx := 0;

  (* Quoted String / Character Literal *)
  IF (ch = "'") OR (ch = '"') THEN
    quote := ch;
    AdvanceChar(lex);
    WHILE (lex^.pos < lex^.len) AND (PeekChar(lex, 0) # quote) DO
      IF PeekChar(lex, 0) = LF THEN
        lex^.lookaheadTok := tkError;
        RETURN;
      END;
      AppendLexChar(lex^.lookaheadLex, idx, PeekChar(lex, 0));
      AdvanceChar(lex);
    END;
    IF PeekChar(lex, 0) # quote THEN
      lex^.lookaheadTok := tkError;
      RETURN;
    END;
    AdvanceChar(lex);
    lex^.lookaheadTok := tkString;
    RETURN;
  END;

  (* Fragment Identifier: .ident *)
  IF (ch = '.') AND IsAlpha(PeekChar(lex, 1)) THEN
    AdvanceChar(lex);
    WHILE (lex^.pos < lex^.len) AND
          (IsAlpha(PeekChar(lex, 0)) OR IsDigit(PeekChar(lex, 0))) DO
      AppendLexChar(lex^.lookaheadLex, idx, PeekChar(lex, 0));
      AdvanceChar(lex);
    END;
    lex^.lookaheadTok := tkFragIdent;
    RETURN;
  END;

  (* Character Code Literal: 0u20 or 0x1F *)
  IF (ch = '0') AND ((PeekChar(lex, 1) = 'u') OR (PeekChar(lex, 1) = 'x')) THEN
    AppendLexChar(lex^.lookaheadLex, idx, ch);
    AdvanceChar(lex);
    AppendLexChar(lex^.lookaheadLex, idx, PeekChar(lex, 0));
    AdvanceChar(lex);
    IF NOT IsHexDigit(PeekChar(lex, 0)) THEN
      lex^.lookaheadTok := tkError;
      RETURN;
    END;
    WHILE (lex^.pos < lex^.len) AND IsHexDigit(PeekChar(lex, 0)) DO
      AppendLexChar(lex^.lookaheadLex, idx, PeekChar(lex, 0));
      AdvanceChar(lex);
    END;
    lex^.lookaheadTok := tkCharCode;
    RETURN;
  END;

  (* Identifiers & Keywords *)
  IF IsAlpha(ch) THEN
    WHILE (lex^.pos < lex^.len) AND
          (IsAlpha(PeekChar(lex, 0)) OR IsDigit(PeekChar(lex, 0))) DO
      AppendLexChar(lex^.lookaheadLex, idx, PeekChar(lex, 0));
      AdvanceChar(lex);
    END;
    IF StrEq(lex^.lookaheadLex, "grammar") THEN
      lex^.lookaheadTok := tkKwGrammar;
    ELSIF StrEq(lex^.lookaheadLex, "reserved") THEN
      lex^.lookaheadTok := tkKwReserved;
    ELSIF StrEq(lex^.lookaheadLex, "alias") THEN
      lex^.lookaheadTok := tkKwAlias;
    ELSE
      lex^.lookaheadTok := tkIdent;
    END;
    RETURN;
  END;

  (* Two-Character Operators *)
  IF (ch = ':') AND (PeekChar(lex, 1) = '=') THEN
    AppendLexChar(lex^.lookaheadLex, idx, ':');
    AppendLexChar(lex^.lookaheadLex, idx, '=');
    AdvanceChar(lex);
    AdvanceChar(lex);
    lex^.lookaheadTok := tkAssign;
    RETURN;
  END;

  IF (ch = '.') AND (PeekChar(lex, 1) = '.') THEN
    AppendLexChar(lex^.lookaheadLex, idx, '.');
    AppendLexChar(lex^.lookaheadLex, idx, '.');
    AdvanceChar(lex);
    AdvanceChar(lex);
    lex^.lookaheadTok := tkDotDot;
    RETURN;
  END;

  (* Single-Character Punctuation & Operators *)
  AppendLexChar(lex^.lookaheadLex, idx, ch);
  AdvanceChar(lex);

  CASE ch OF
    '=' : lex^.lookaheadTok := tkEqual; |
    '|' : lex^.lookaheadTok := tkBar; |
    ',' : lex^.lookaheadTok := tkComma; |
    ';' : lex^.lookaheadTok := tkSemicolon; |
    '(' : lex^.lookaheadTok := tkLParen; |
    ')' : lex^.lookaheadTok := tkRParen; |
    '?' : lex^.lookaheadTok := tkOpt; |
    '*' : lex^.lookaheadTok := tkStar; |
    '+' : lex^.lookaheadTok := tkPlus;
  ELSE
    lex^.lookaheadTok := tkError;
  END;
END ScanNext;

(* --- Initialization & Public API --- *)

PROCEDURE InitLexerState ( lex : Lexer );
BEGIN
  lex^.pos            := 0;
  lex^.line           := 1;
  lex^.col            := 1;
  lex^.consumedTok    := tkEof;
  lex^.consumedLex[0] := NUL;
  lex^.consumedLine   := 1;
  lex^.consumedCol    := 1;
  ScanNext(lex);
END InitLexerState;

PROCEDURE OpenFile
  ( fileName   : ARRAY OF CHAR;
    VAR lexer  : Lexer;
    VAR status : Status ) : BOOLEAN;
VAR
  f      : File;
  b      : BYTE;
  newBuf : CharBufPtr;
  i      : CARDINAL;
BEGIN
  lexer := NIL;
  OpenInput(f, fileName);
  IF NOT Done() THEN
    status := stFileNotFound;
    RETURN FALSE;
  END;

  ALLOCATE(lexer, TSIZE(LexerDesc));
  IF lexer = NIL THEN
    Close(f);
    status := stOutOfMemory;
    RETURN FALSE;
  END;

  lexer^.cap := InitBufCap;
  ALLOCATE(lexer^.buf, lexer^.cap);
  IF lexer^.buf = NIL THEN
    DEALLOCATE(lexer, TSIZE(LexerDesc));
    lexer := NIL;
    Close(f);
    status := stOutOfMemory;
    RETURN FALSE;
  END;

  lexer^.len := 0;
  LOOP
    GetByte(f, b);
    IF NOT Done() THEN
      EXIT;
    END;
    IF lexer^.len + 1 >= lexer^.cap THEN
      ALLOCATE(newBuf, lexer^.cap * 2);
      IF newBuf = NIL THEN
        DEALLOCATE(lexer^.buf, lexer^.cap);
        DEALLOCATE(lexer, TSIZE(LexerDesc));
        lexer := NIL;
        Close(f);
        status := stOutOfMemory;
        RETURN FALSE;
      END;
      FOR i := 0 TO lexer^.len - 1 DO
        newBuf^[i] := lexer^.buf^[i];
      END;
      DEALLOCATE(lexer^.buf, lexer^.cap);
      lexer^.buf := newBuf;
      lexer^.cap := lexer^.cap * 2;
    END;
    lexer^.buf^[lexer^.len] := VAL(CHAR, b);
    INC(lexer^.len);
  END;
  Close(f);

  IF lexer^.len = 0 THEN
    DEALLOCATE(lexer^.buf, lexer^.cap);
    DEALLOCATE(lexer, TSIZE(LexerDesc));
    lexer := NIL;
    status := stEmptyInput;
    RETURN FALSE;
  END;

  lexer^.buf^[lexer^.len] := NUL;
  InitLexerState(lexer);
  status := stSuccess;
  RETURN TRUE;
END OpenFile;

PROCEDURE OpenString
  ( source     : ARRAY OF CHAR;
    VAR lexer  : Lexer;
    VAR status : Status ) : BOOLEAN;
VAR
  srcLen, i : CARDINAL;
BEGIN
  lexer := NIL;
  srcLen := Length(source);
  IF srcLen = 0 THEN
    status := stEmptyInput;
    RETURN FALSE;
  END;

  ALLOCATE(lexer, TSIZE(LexerDesc));
  IF lexer = NIL THEN
    status := stOutOfMemory;
    RETURN FALSE;
  END;

  lexer^.cap := srcLen + 1;
  ALLOCATE(lexer^.buf, lexer^.cap);
  IF lexer^.buf = NIL THEN
    DEALLOCATE(lexer, TSIZE(LexerDesc));
    lexer := NIL;
    status := stOutOfMemory;
    RETURN FALSE;
  END;

  FOR i := 0 TO srcLen - 1 DO
    lexer^.buf^[i] := source[i];
  END;
  lexer^.buf^[srcLen] := NUL;
  lexer^.len := srcLen;

  InitLexerState(lexer);
  status := stSuccess;
  RETURN TRUE;
END OpenString;

PROCEDURE lookaheadSym ( lexer : Lexer ) : Token;
BEGIN
  IF lexer = NIL THEN
    RETURN tkEof;
  END;
  RETURN lexer^.lookaheadTok;
END lookaheadSym;

PROCEDURE consumeSym ( lexer : Lexer ) : Token;
BEGIN
  IF lexer = NIL THEN
    RETURN tkEof;
  END;
  lexer^.consumedTok  := lexer^.lookaheadTok;
  Assign(lexer^.consumedLex, lexer^.lookaheadLex);
  lexer^.consumedLine := lexer^.lookaheadLine;
  lexer^.consumedCol  := lexer^.lookaheadCol;

  IF lexer^.lookaheadTok # tkEof THEN
    ScanNext(lexer);
  END;
  RETURN lexer^.consumedTok;
END consumeSym;

PROCEDURE GetLexeme
  ( lexer      : Lexer;
    ctx        : Context;
    VAR lexeme : ARRAY OF CHAR );
BEGIN
  IF lexer = NIL THEN
    lexeme[0] := NUL;
  ELSIF ctx = ConsumedSym THEN
    Assign(lexeme, lexer^.consumedLex);
  ELSE
    Assign(lexeme, lexer^.lookaheadLex);
  END;
END GetLexeme;

PROCEDURE GetPos
  ( lexer         : Lexer;
    ctx           : Context;
    VAR line, col : CARDINAL );
BEGIN
  IF lexer = NIL THEN
    line := 0;
    col  := 0;
  ELSIF ctx = ConsumedSym THEN
    line := lexer^.consumedLine;
    col  := lexer^.consumedCol;
  ELSE
    line := lexer^.lookaheadLine;
    col  := lexer^.lookaheadCol;
  END;
END GetPos;

PROCEDURE Close ( VAR lexer : Lexer );
BEGIN
  IF lexer # NIL THEN
    IF lexer^.buf # NIL THEN
      DEALLOCATE(lexer^.buf, lexer^.cap);
    END;
    DEALLOCATE(lexer, TSIZE(LexerDesc));
    lexer := NIL;
  END;
END Close;

END GllLexer.
