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

IMPLEMENTATION MODULE M2Tk;

FROM SYSTEM IMPORT ADDRESS, ADR;
FROM Strings IMPORT Assign, Append, Length;
FROM TclTk IMPORT
  TCL_OK,
  TclInterp, ClientData, TclCmdProc,
  Tcl_CreateInterp, Tcl_Init, Tk_Init,
  Tcl_Eval, Tcl_GetStringResult,
  Tcl_CreateCommand, Tk_MainLoop;

CONST
  NUL = CHR(0);
  TAB = CHR(9);
  LF  = CHR(10);
  FF  = CHR(12);
  CR  = CHR(13);

  MaxCmdLen     = 4096;
  MaxEscapedLen = 1024;
  MaxResultLen  = 512;
  MaxNumLen     = 32;
  MaxCallbacks  = 64;

TYPE
  CmdStr     = ARRAY [0..MaxCmdLen-1] OF CHAR;
  EscapedStr = ARRAY [0..MaxEscapedLen-1] OF CHAR;
  ResultStr  = ARRAY [0..MaxResultLen-1] OF CHAR;
  NumStr     = ARRAY [0..MaxNumLen-1] OF CHAR;
  CStrPtr    = POINTER TO ARRAY [0..MaxResultLen-1] OF CHAR;

VAR
  cbCounter : CARDINAL;

(* --- Low-Level String & Number Helpers --- *)

PROCEDURE AppendChar ( VAR dst : ARRAY OF CHAR; ch : CHAR );
VAR
  len : CARDINAL;
BEGIN
  len := Length(dst);
  IF len < HIGH(dst) THEN
    dst[len] := ch;
    dst[len + 1] := NUL;
  END;
END AppendChar;

(* Escapes text as a single safe Tcl word using backslash escaping so
   characters like {, }, [, ], ", ', $, \, and spaces never break Tcl_Eval *)
PROCEDURE AppendTclWord ( VAR cmd : CmdStr; text : ARRAY OF CHAR );
VAR
  i, len : CARDINAL;
  ch     : CHAR;
BEGIN
  len := Length(text);
  IF len = 0 THEN
    Append(cmd, "{}");
    RETURN;
  END;

  FOR i := 0 TO len - 1 DO
    ch := text[i];
    CASE ch OF
      ' ', TAB, LF, CR,
      '{', '}', '[', ']', '"', '$', ';', '\' :
        AppendChar(cmd, '\');
        AppendChar(cmd, ch);
    ELSE
      AppendChar(cmd, ch);
    END;
  END;
END AppendTclWord;

PROCEDURE AppendInt ( VAR cmd : CmdStr; val : INTEGER );
VAR
  buf   : NumStr;
  idx   : CARDINAL;
  neg   : BOOLEAN;
  uval  : CARDINAL;
BEGIN
  IF val = 0 THEN
    AppendChar(cmd, '0');
    RETURN;
  END;

  neg := val < 0;
  IF neg THEN
    uval := VAL(CARDINAL, -val);
  ELSE
    uval := VAL(CARDINAL, val);
  END;

  idx := 0;
  WHILE (uval > 0) AND (idx < MaxNumLen - 1) DO
    buf[idx] := CHR(ORD('0') + (uval MOD 10));
    INC(idx);
    uval := uval DIV 10;
  END;

  IF neg THEN
    AppendChar(cmd, '-');
  END;
  WHILE idx > 0 DO
    DEC(idx);
    AppendChar(cmd, buf[idx]);
  END;
END AppendInt;

PROCEDURE CopyCString ( src : ADDRESS; VAR dst : ResultStr );
VAR
  p : CStrPtr;
  i : CARDINAL;
BEGIN
  dst[0] := NUL;
  IF src = NIL THEN
    RETURN;
  END;
  p := src;
  i := 0;
  WHILE (i < MaxResultLen - 1) AND (p^[i] # NUL) DO
    dst[i] := p^[i];
    INC(i);
  END;
  dst[i] := NUL;
END CopyCString;

PROCEDURE ParseIntAt
  ( str     : ARRAY OF CHAR;
    VAR pos : CARDINAL;
    VAR val : INTEGER ) : BOOLEAN;
VAR
  neg      : BOOLEAN;
  hasDigit : BOOLEAN;
  acc      : INTEGER;
BEGIN
  val := 0;
  WHILE (pos <= HIGH(str)) AND (str[pos] = ' ') DO
    INC(pos);
  END;
  IF (pos > HIGH(str)) OR (str[pos] = NUL) THEN
    RETURN FALSE;
  END;

  neg := FALSE;
  IF str[pos] = '-' THEN
    neg := TRUE;
    INC(pos);
  ELSIF str[pos] = '+' THEN
    INC(pos);
  END;

  acc := 0;
  hasDigit := FALSE;
  WHILE (pos <= HIGH(str)) AND (str[pos] >= '0') AND (str[pos] <= '9') DO
    hasDigit := TRUE;
    acc := (acc * 10) + VAL(INTEGER, ORD(str[pos]) - ORD('0'));
    INC(pos);
  END;

  IF NOT hasDigit THEN
    RETURN FALSE;
  END;
  IF neg THEN
    val := -acc;
  ELSE
    val := acc;
  END;
  RETURN TRUE;
END ParseIntAt;

PROCEDURE ExecCmd ( interp : TclInterp; VAR cmd : CmdStr ) : BOOLEAN;
BEGIN
  IF interp = NIL THEN
    RETURN FALSE;
  END;
  RETURN Tcl_Eval(interp, ADR(cmd)) = TCL_OK;
END ExecCmd;

PROCEDURE NoDelete ( data : ClientData );
BEGIN
END NoDelete;

(* --- Lifecycle & Event Loop --- *)

PROCEDURE Init () : TclInterp;
VAR
  interp : TclInterp;
BEGIN
  cbCounter := 0;
  interp := Tcl_CreateInterp();
  IF interp = NIL THEN
    RETURN NIL;
  END;
  IF Tcl_Init(interp) # TCL_OK THEN
    RETURN NIL;
  END;
  IF Tk_Init(interp) # TCL_OK THEN
    RETURN NIL;
  END;
  RETURN interp;
END Init;

PROCEDURE MainLoop;
BEGIN
  Tk_MainLoop();
END MainLoop;

PROCEDURE UpdateIdleTasks ( interp : TclInterp );
VAR
  cmd : CmdStr;
BEGIN
  Assign(cmd, "update idletasks");
  IF ExecCmd(interp, cmd) THEN
  END;
END UpdateIdleTasks;

PROCEDURE Eval ( interp : TclInterp; script : ARRAY OF CHAR ) : BOOLEAN;
VAR
  cmd : CmdStr;
BEGIN
  Assign(cmd, script);
  RETURN ExecCmd(interp, cmd);
END Eval;

(* --- Top-Level Window & Basic Widgets --- *)

PROCEDURE SetTitle ( interp : TclInterp; title : ARRAY OF CHAR );
VAR
  cmd : CmdStr;
BEGIN
  Assign(cmd, "wm title . ");
  AppendTclWord(cmd, title);
  IF ExecCmd(interp, cmd) THEN
  END;
END SetTitle;

PROCEDURE Withdraw ( interp : TclInterp; winPath : ARRAY OF CHAR );
VAR
  cmd : CmdStr;
BEGIN
  Assign(cmd, "wm withdraw ");
  Append(cmd, winPath);
  IF ExecCmd(interp, cmd) THEN
  END;
END Withdraw;

PROCEDURE TopLevel ( interp : TclInterp; winPath : ARRAY OF CHAR );
VAR
  cmd : CmdStr;
BEGIN
  Assign(cmd, "toplevel ");
  Append(cmd, winPath);
  IF ExecCmd(interp, cmd) THEN
  END;
END TopLevel;

PROCEDURE Button
  ( interp  : TclInterp;
    path    : ARRAY OF CHAR;
    text    : ARRAY OF CHAR;
    onClick : TclCmdProc );
VAR
  cmd    : CmdStr;
  cbName : NumStr;
BEGIN
  INC(cbCounter);
  Assign(cbName, "m2cb_");
  AppendInt(cbName, VAL(INTEGER, cbCounter));

  IF Tcl_CreateCommand(interp, ADR(cbName), onClick, NIL, NoDelete) = NIL THEN
    RETURN;
  END;

  Assign(cmd, "button ");
  Append(cmd, path);
  Append(cmd, " -text ");
  AppendTclWord(cmd, text);
  Append(cmd, " -command ");
  Append(cmd, cbName);
  IF ExecCmd(interp, cmd) THEN
  END;
END Button;

PROCEDURE Label
  ( interp : TclInterp;
    path   : ARRAY OF CHAR;
    text   : ARRAY OF CHAR );
VAR
  cmd : CmdStr;
BEGIN
  Assign(cmd, "label ");
  Append(cmd, path);
  Append(cmd, " -text ");
  AppendTclWord(cmd, text);
  IF ExecCmd(interp, cmd) THEN
  END;
END Label;

PROCEDURE SetLabelText
  ( interp : TclInterp;
    path   : ARRAY OF CHAR;
    text   : ARRAY OF CHAR );
VAR
  cmd : CmdStr;
BEGIN
  Assign(cmd, path);
  Append(cmd, " configure -text ");
  AppendTclWord(cmd, text);
  IF ExecCmd(interp, cmd) THEN
  END;
END SetLabelText;

PROCEDURE Pack
  ( interp : TclInterp;
    path   : ARRAY OF CHAR;
    opts   : ARRAY OF CHAR );
VAR
  cmd : CmdStr;
BEGIN
  Assign(cmd, "pack ");
  Append(cmd, path);
  IF Length(opts) > 0 THEN
    Append(cmd, " ");
    Append(cmd, opts);
  END;
  IF ExecCmd(interp, cmd) THEN
  END;
END Pack;

(* --- Font Metrics (Essential for Bubble Sizing) --- *)

PROCEDURE TextWidth
  ( interp : TclInterp;
    font   : ARRAY OF CHAR;
    text   : ARRAY OF CHAR ) : INTEGER;
VAR
  cmd : CmdStr;
  res : ResultStr;
  pos : CARDINAL;
  w   : INTEGER;
BEGIN
  Assign(cmd, "font measure ");
  AppendTclWord(cmd, font);
  Append(cmd, " ");
  AppendTclWord(cmd, text);

  IF NOT ExecCmd(interp, cmd) THEN
    RETURN 0;
  END;

  CopyCString(Tcl_GetStringResult(interp), res);
  pos := 0;
  IF ParseIntAt(res, pos, w) THEN
    RETURN w;
  END;
  RETURN 0;
END TextWidth;

PROCEDURE FontLineSpace
  ( interp : TclInterp;
    font   : ARRAY OF CHAR ) : INTEGER;
VAR
  cmd : CmdStr;
  res : ResultStr;
  pos : CARDINAL;
  ls  : INTEGER;
BEGIN
  Assign(cmd, "font metrics ");
  AppendTclWord(cmd, font);
  Append(cmd, " -linespace");

  IF NOT ExecCmd(interp, cmd) THEN
    RETURN 16;
  END;

  CopyCString(Tcl_GetStringResult(interp), res);
  pos := 0;
  IF ParseIntAt(res, pos, ls) THEN
    RETURN ls;
  END;
  RETURN 16;
END FontLineSpace;

(* --- Canvas Creation & Management --- *)

PROCEDURE Canvas
  ( interp : TclInterp;
    path   : ARRAY OF CHAR;
    width  : INTEGER;
    height : INTEGER;
    bg     : ARRAY OF CHAR );
VAR
  cmd : CmdStr;
BEGIN
  Assign(cmd, "canvas ");
  Append(cmd, path);
  Append(cmd, " -width ");
  AppendInt(cmd, width);
  Append(cmd, " -height ");
  AppendInt(cmd, height);
  Append(cmd, " -bg ");
  AppendTclWord(cmd, bg);
  IF ExecCmd(interp, cmd) THEN
  END;
END Canvas;

PROCEDURE ClearCanvas ( interp : TclInterp; canvasPath : ARRAY OF CHAR );
VAR
  cmd : CmdStr;
BEGIN
  Assign(cmd, canvasPath);
  Append(cmd, " delete all");
  IF ExecCmd(interp, cmd) THEN
  END;
END ClearCanvas;

PROCEDURE ConfigureScrollRegion
  ( interp         : TclInterp;
    canvasPath     : ARRAY OF CHAR;
    x1, y1, x2, y2 : INTEGER );
VAR
  cmd : CmdStr;
BEGIN
  Assign(cmd, canvasPath);
  Append(cmd, " configure -scrollregion {");
  AppendInt(cmd, x1);
  Append(cmd, " ");
  AppendInt(cmd, y1);
  Append(cmd, " ");
  AppendInt(cmd, x2);
  Append(cmd, " ");
  AppendInt(cmd, y2);
  Append(cmd, "}");
  IF ExecCmd(interp, cmd) THEN
  END;
END ConfigureScrollRegion;

(* --- Canvas Drawing Primitives --- *)

PROCEDURE DrawLine
  ( interp     : TclInterp;
    canvasPath : ARRAY OF CHAR;
    x1, y1     : INTEGER;
    x2, y2     : INTEGER;
    width      : INTEGER;
    fill       : ARRAY OF CHAR;
    arrow      : ArrowStyle );
VAR
  cmd : CmdStr;
BEGIN
  Assign(cmd, canvasPath);
  Append(cmd, " create line ");
  AppendInt(cmd, x1);
  Append(cmd, " ");
  AppendInt(cmd, y1);
  Append(cmd, " ");
  AppendInt(cmd, x2);
  Append(cmd, " ");
  AppendInt(cmd, y2);
  Append(cmd, " -width ");
  AppendInt(cmd, width);
  Append(cmd, " -fill ");
  AppendTclWord(cmd, fill);

  CASE arrow OF
    arNone :
      Append(cmd, " -arrow none");
  | arFirst :
      Append(cmd, " -arrow first");
  | arLast :
      Append(cmd, " -arrow last");
  | arBoth :
      Append(cmd, " -arrow both");
  END;

  IF ExecCmd(interp, cmd) THEN
  END;
END DrawLine;

PROCEDURE DrawArc
  ( interp     : TclInterp;
    canvasPath : ARRAY OF CHAR;
    x1, y1     : INTEGER;
    x2, y2     : INTEGER;
    startDeg   : INTEGER;
    extentDeg  : INTEGER;
    width      : INTEGER;
    outline    : ARRAY OF CHAR;
    style      : ArcStyle );
VAR
  cmd : CmdStr;
BEGIN
  Assign(cmd, canvasPath);
  Append(cmd, " create arc ");
  AppendInt(cmd, x1);
  Append(cmd, " ");
  AppendInt(cmd, y1);
  Append(cmd, " ");
  AppendInt(cmd, x2);
  Append(cmd, " ");
  AppendInt(cmd, y2);
  Append(cmd, " -start ");
  AppendInt(cmd, startDeg);
  Append(cmd, " -extent ");
  AppendInt(cmd, extentDeg);
  Append(cmd, " -width ");
  AppendInt(cmd, width);
  Append(cmd, " -outline ");
  AppendTclWord(cmd, outline);

  CASE style OF
    arcPieSlice :
      Append(cmd, " -style pieslice");
  | arcChord :
      Append(cmd, " -style chord");
  | arcArc :
      Append(cmd, " -style arc");
  END;

  IF ExecCmd(interp, cmd) THEN
  END;
END DrawArc;

PROCEDURE DrawRect
  ( interp     : TclInterp;
    canvasPath : ARRAY OF CHAR;
    x1, y1     : INTEGER;
    x2, y2     : INTEGER;
    width      : INTEGER;
    fill       : ARRAY OF CHAR;
    outline    : ARRAY OF CHAR );
VAR
  cmd : CmdStr;
BEGIN
  Assign(cmd, canvasPath);
  Append(cmd, " create rectangle ");
  AppendInt(cmd, x1);
  Append(cmd, " ");
  AppendInt(cmd, y1);
  Append(cmd, " ");
  AppendInt(cmd, x2);
  Append(cmd, " ");
  AppendInt(cmd, y2);
  Append(cmd, " -width ");
  AppendInt(cmd, width);
  Append(cmd, " -fill ");
  AppendTclWord(cmd, fill);
  Append(cmd, " -outline ");
  AppendTclWord(cmd, outline);

  IF ExecCmd(interp, cmd) THEN
  END;
END DrawRect;

PROCEDURE DrawOval
  ( interp     : TclInterp;
    canvasPath : ARRAY OF CHAR;
    x1, y1     : INTEGER;
    x2, y2     : INTEGER;
    width      : INTEGER;
    fill       : ARRAY OF CHAR;
    outline    : ARRAY OF CHAR );
VAR
  cmd : CmdStr;
BEGIN
  Assign(cmd, canvasPath);
  Append(cmd, " create oval ");
  AppendInt(cmd, x1);
  Append(cmd, " ");
  AppendInt(cmd, y1);
  Append(cmd, " ");
  AppendInt(cmd, x2);
  Append(cmd, " ");
  AppendInt(cmd, y2);
  Append(cmd, " -width ");
  AppendInt(cmd, width);
  Append(cmd, " -fill ");
  AppendTclWord(cmd, fill);
  Append(cmd, " -outline ");
  AppendTclWord(cmd, outline);

  IF ExecCmd(interp, cmd) THEN
  END;
END DrawOval;

PROCEDURE DrawText
  ( interp     : TclInterp;
    canvasPath : ARRAY OF CHAR;
    x, y       : INTEGER;
    text       : ARRAY OF CHAR;
    font       : ARRAY OF CHAR;
    fill       : ARRAY OF CHAR;
    anchor     : Anchor );
VAR
  cmd : CmdStr;
BEGIN
  Assign(cmd, canvasPath);
  Append(cmd, " create text ");
  AppendInt(cmd, x);
  Append(cmd, " ");
  AppendInt(cmd, y);
  Append(cmd, " -text ");
  AppendTclWord(cmd, text);
  Append(cmd, " -font ");
  AppendTclWord(cmd, font);
  Append(cmd, " -fill ");
  AppendTclWord(cmd, fill);

  CASE anchor OF
    anCenter :
      Append(cmd, " -anchor center");
  | anNorth :
      Append(cmd, " -anchor n");
  | anNorthEast :
      Append(cmd, " -anchor ne");
  | anEast :
      Append(cmd, " -anchor e");
  | anSouthEast :
      Append(cmd, " -anchor se");
  | anSouth :
      Append(cmd, " -anchor s");
  | anSouthWest :
      Append(cmd, " -anchor sw");
  | anWest :
      Append(cmd, " -anchor w");
  | anNorthWest :
      Append(cmd, " -anchor nw");
  END;

  IF ExecCmd(interp, cmd) THEN
  END;
END DrawText;

(* --- Canvas Bounding Box & PostScript Export --- *)

PROCEDURE CanvasBBoxAll
  ( interp             : TclInterp;
    canvasPath         : ARRAY OF CHAR;
    VAR x1, y1, x2, y2 : INTEGER );
VAR
  cmd : CmdStr;
  res : ResultStr;
  pos : CARDINAL;
BEGIN
  x1 := 0;
  y1 := 0;
  x2 := 0;
  y2 := 0;

  Assign(cmd, canvasPath);
  Append(cmd, " bbox all");
  IF NOT ExecCmd(interp, cmd) THEN
    RETURN;
  END;

  CopyCString(Tcl_GetStringResult(interp), res);
  pos := 0;
  IF ParseIntAt(res, pos, x1) AND
     ParseIntAt(res, pos, y1) AND
     ParseIntAt(res, pos, x2) AND
     ParseIntAt(res, pos, y2) THEN
  END;
END CanvasBBoxAll;

PROCEDURE SavePostScript
  ( interp     : TclInterp;
    canvasPath : ARRAY OF CHAR;
    fileName   : ARRAY OF CHAR;
    x, y       : INTEGER;
    width      : INTEGER;
    height     : INTEGER ) : BOOLEAN;
VAR
  cmd : CmdStr;
BEGIN
  Assign(cmd, canvasPath);
  Append(cmd, " postscript -file ");
  AppendTclWord(cmd, fileName);
  Append(cmd, " -x ");
  AppendInt(cmd, x);
  Append(cmd, " -y ");
  AppendInt(cmd, y);
  Append(cmd, " -width ");
  AppendInt(cmd, width);
  Append(cmd, " -height ");
  AppendInt(cmd, height);

  RETURN ExecCmd(interp, cmd);
END SavePostScript;

END M2Tk.
