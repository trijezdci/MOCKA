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

MODULE SyntaxViz;

(* Syntax Diagram Creator *)

FROM SYSTEM IMPORT ADDRESS, ADR;
FROM Arguments IMPORT ArgTable, GetArgs;
FROM Strings IMPORT Assign, Append, Length;
FROM BasicIO IMPORT WriteString, WriteCard, WriteLn, Exit;
FROM TclTk IMPORT TCL_OK, TclInterp, ClientData;
FROM M2Tk IMPORT
  Init, MainLoop, UpdateIdleTasks, Eval,
  SetTitle, TopLevel, Button, Label, SetLabelText,
  Pack, Canvas;
FROM GllParser IMPORT
  Flags, StatusInfo, GetDefaultFlags, ParseFile;
FROM Railroad IMPORT
  Style, Status, ProdFilter,
  GetDefaultStyle, DrawProduction, ExportProductionPS, ExportGrammarPS;
IMPORT EbnfAst;

CONST
  NUL = CHR(0);
  TAB = CHR(9);
  LF  = CHR(10);
  FF  = CHR(12);
  CR  = CHR(13);

  MaxPathLen = 256;
  MaxNameLen = 128;
  InitCanvasW = 800;
  InitCanvasH = 300;

TYPE
  PathStr   = ARRAY [0..MaxPathLen-1] OF CHAR;
  NameStr   = ARRAY [0..MaxNameLen-1] OF CHAR;
  ArgPtr    = POINTER TO ARRAY [0..MaxPathLen-1] OF CHAR;

VAR
  interp        : TclInterp;
  grammarAst    : EbnfAst.Node;
  diagStyle     : Style;
  gllFile       : PathStr;
  outPrefix     : PathStr;
  singleRule    : NameStr;
  hasSingleRule : BOOLEAN;

(* --- CLI & Filename Helpers --- *)

PROCEDURE CopyArg ( arg : ADDRESS; VAR dst : ARRAY OF CHAR );
VAR
  p : ArgPtr;
  i : CARDINAL;
BEGIN
  dst[0] := NUL;
  IF arg = NIL THEN
    RETURN;
  END;
  p := arg;
  i := 0;
  WHILE (i < HIGH(dst)) AND (p^[i] # NUL) DO
    dst[i] := p^[i];
    INC(i);
  END;
  dst[i] := NUL;
END CopyArg;

PROCEDURE DerivePrefix ( fileName : ARRAY OF CHAR; VAR prefix : PathStr );
VAR
  len, i     : CARDINAL;
  start, dot : CARDINAL;
BEGIN
  len := Length(fileName);
  start := 0;
  IF len > 0 THEN
    FOR i := 0 TO len - 1 DO
      IF (fileName[i] = '/') OR (fileName[i] = '\') THEN
        start := i + 1;
      END;
    END;
  END;

  dot := len;
  IF len > start THEN
    i := len;
    WHILE i > start DO
      DEC(i);
      IF fileName[i] = '.' THEN
        dot := i;
        EXIT;
      END;
    END;
  END;

  len := 0;
  WHILE (start < dot) AND (len < MaxPathLen - 1) DO
    prefix[len] := fileName[start];
    INC(len);
    INC(start);
  END;
  prefix[len] := NUL;
END DerivePrefix;

PROCEDURE ReportRailroadStatus ( st : Status; what : ARRAY OF CHAR );
BEGIN
  CASE st OF
    stSuccess :
      SetLabelText(interp, ".status", "Ready");
  | stEmptyAst :
      SetLabelText(interp, ".status", "Error: Empty grammar");
  | stRuleNotFound :
      SetLabelText(interp, ".status", "Error: Rule not found");
  | stCanvasError :
      SetLabelText(interp, ".status", "Error: Tk canvas error");
  | stFileError :
      SetLabelText(interp, ".status", "Error: Failed writing .ps file");
  END;
  IF st = stSuccess THEN
    WriteString("Exported: ");
    WriteString(what);
    WriteLn;
  END;
END ReportRailroadStatus;

(* --- Tk Button Callbacks --- *)

PROCEDURE OnDrawAll
  ( data   : ClientData;
    ip     : TclInterp;
    argc   : INTEGER;
    argv   : ArgTable ) : INTEGER;
VAR
  st : Status;
BEGIN
  SetLabelText(interp, ".status", "Drawing all diagrams...");
  UpdateIdleTasks(interp);
  st := ExportGrammarPS(interp, ".bb.c", grammarAst, pfAll, outPrefix, diagStyle);
  ReportRailroadStatus(st, "all diagrams");
  RETURN TCL_OK;
END OnDrawAll;

PROCEDURE OnDrawTerminals
  ( data   : ClientData;
    ip     : TclInterp;
    argc   : INTEGER;
    argv   : ArgTable ) : INTEGER;
VAR
  st : Status;
BEGIN
  SetLabelText(interp, ".status", "Drawing all terminals...");
  UpdateIdleTasks(interp);
  st := ExportGrammarPS(interp, ".bb.c", grammarAst, pfTerminals, outPrefix, diagStyle);
  ReportRailroadStatus(st, "all terminals");
  RETURN TCL_OK;
END OnDrawTerminals;

PROCEDURE OnDrawNonTerminals
  ( data   : ClientData;
    ip     : TclInterp;
    argc   : INTEGER;
    argv   : ArgTable ) : INTEGER;
VAR
  st : Status;
BEGIN
  SetLabelText(interp, ".status", "Drawing all non-terminals...");
  UpdateIdleTasks(interp);
  st := ExportGrammarPS(interp, ".bb.c", grammarAst, pfNonTerminals, outPrefix, diagStyle);
  ReportRailroadStatus(st, "all non-terminals");
  RETURN TCL_OK;
END OnDrawNonTerminals;

PROCEDURE OnQuit
  ( data   : ClientData;
    ip     : TclInterp;
    argc   : INTEGER;
    argv   : ArgTable ) : INTEGER;
BEGIN
  EbnfAst.Dispose(grammarAst);
  Exit(0);
  RETURN TCL_OK;
END OnQuit;

(* --- Main Entry Point --- *)

VAR
  argc     : SHORTCARD;
  argv     : ArgTable;
  pFlags   : Flags;
  pInfo    : StatusInfo;
  outFile  : PathStr;
  rStatus  : Status;
  titleStr : PathStr;

BEGIN
  GetArgs(argc, argv);
  IF argc < 2 THEN
    WriteString("Usage: SyntaxViz <grammar.gll> [production]");
    WriteLn;
    Exit(1);
  END;

  CopyArg(argv^[1], gllFile);
  DerivePrefix(gllFile, outPrefix);

  hasSingleRule := FALSE;
  singleRule[0] := NUL;
  IF argc >= 3 THEN
    CopyArg(argv^[2], singleRule);
    hasSingleRule := Length(singleRule) > 0;
  END;

  GetDefaultFlags(pFlags);
  IF NOT ParseFile(gllFile, pFlags, grammarAst, pInfo) THEN
    WriteString(gllFile);
    IF pInfo.line > 0 THEN
      WriteString(":");
      WriteCard(pInfo.line, 1);
      WriteString(":");
      WriteCard(pInfo.column, 1);
    END;
    WriteString(": ");
    WriteString(pInfo.message);
    WriteLn;
    Exit(1);
  END;

  interp := Init();
  IF interp = NIL THEN
    WriteString("SyntaxViz: Failed to initialize Tcl/Tk");
    WriteLn;
    EbnfAst.Dispose(grammarAst);
    Exit(1);
  END;

  GetDefaultStyle(diagStyle);

  (* Build Control Menu Window *)
  Assign(titleStr, "SyntaxViz - ");
  Append(titleStr, outPrefix);
  SetTitle(interp, titleStr);

  Button(interp, ".bAll",     "Draw all diagrams",      OnDrawAll);
  Button(interp, ".bTerms",   "Draw all Terminals",     OnDrawTerminals);
  Button(interp, ".bNonTerm", "Draw all Non-Terminals", OnDrawNonTerminals);
  Button(interp, ".bQuit",    "Quit",                   OnQuit);
  Label(interp,  ".status",   "Ready");

  Pack(interp, ".bAll",     "-side top -fill x -expand 0");
  Pack(interp, ".bTerms",   "-side top -fill x -expand 0");
  Pack(interp, ".bNonTerm", "-side top -fill x -expand 0");
  Pack(interp, ".bQuit",    "-side top -fill x -expand 0 -pady {0 8}");
  Pack(interp, ".status",   "-side top -fill x -expand 0");

  (* Build Diagram Preview Canvas Window *)
  TopLevel(interp, ".bb");
  IF Eval(interp, "wm title .bb {Syntax Diagram}") THEN
  END;
  Canvas(interp, ".bb.c", InitCanvasW, InitCanvasH, "white");
  Pack(interp, ".bb.c", "-side top -fill both -expand 1");
  UpdateIdleTasks(interp);

  (* If a single production was given on the command line, render & export it immediately *)
  IF hasSingleRule THEN
    Assign(outFile, outPrefix);
    IF Length(outPrefix) > 0 THEN
      Append(outFile, "-");
    END;
    Append(outFile, singleRule);
    Append(outFile, ".ps");

    rStatus := ExportProductionPS(interp, ".bb.c", grammarAst, singleRule, outFile, diagStyle);
    IF rStatus = stRuleNotFound THEN
      WriteString("SyntaxViz: Production not found: ");
      WriteString(singleRule);
      WriteLn;
      SetLabelText(interp, ".status", "Rule not found");
    ELSE
      ReportRailroadStatus(rStatus, outFile);
    END;
  END;

  MainLoop();
END SyntaxViz.
