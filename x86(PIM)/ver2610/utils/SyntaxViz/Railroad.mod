(*!m2pim+mocka*)

(* ------------------------------------------------------------------------ *
 * SyntaxViz Version 1.0                                                    *
 *                                                                          *
 * Tk Toolkit Application for EBNF Grammar Visualisation                    *
 *                                                                          *
 * Copyright (C) 2026 by Benjamin Kowarsch <trijezdci@github>               *
 *                                                                          *
 * License: GNU General Public License Version 2 (GPL2)                     *
 *                                                                          *
 * Usage: SyntaxViz grammar-file.gll [production-name]                      *
 * ------------------------------------------------------------------------ *)

IMPLEMENTATION MODULE Railroad;

(* Syntax/Railroad Diagram Generator *)

(* Renderer based on SQLite's bubble diagram generator tcl/tk script *)

FROM TclTk IMPORT TclInterp;
FROM Strings IMPORT Assign, Append, Length, StrEq;
FROM M2Tk IMPORT
  Anchor, ArrowStyle, ArcStyle,
  ClearCanvas, UpdateIdleTasks, TextWidth, FontLineSpace,
  DrawLine, DrawArc, DrawRect, DrawOval, DrawText,
  CanvasBBoxAll, SavePostScript;
IMPORT EbnfAst;

CONST
  NUL = CHR(0);
  TAB = CHR(9);
  LF  = CHR(10);
  FF  = CHR(12);
  CR  = CHR(13);

  MaxTextLen     = 512;
  MaxPathLen     = 256;
  MaxChildBoxes  = 128;

  DefaultRadius  = 9;
  DefaultHSep    = 15;
  DefaultVSep    = 7;
  DefaultLWidth  = 3;
  DefaultMaxCols = 8;

  PadLeftRight   = 8;
  PadTopBottom   = 4;
  OrArrowSpace   = 25; (* 20 + 2 * LWIDTH - 1 *)
  DiagramMargin  = 4;
  BulletDiam     = 6;

TYPE
  TextStr = ARRAY [0..MaxTextLen-1] OF CHAR;
  PathStr = ARRAY [0..MaxPathLen-1] OF CHAR;

  (* Bounding box relative to the track entry/exit baseline y = 0 *)
TYPE Box = RECORD
  w      : INTEGER; (* total horizontal width *)
  top    : INTEGER; (* extent above baseline (<= 0) *)
  bottom : INTEGER; (* extent below baseline (>= 0) *)
END; (* Box *)

  TurnDir =
    ( tdRightDown,
      tdDownRight,
      tdRightUp,
      tdUpRight,
      tdLeftDown,
      tdDownLeft,
      tdLeftUp,
      tdUpLeft );

(* --- Style Initialization --- *)

PROCEDURE GetDefaultStyle ( VAR style : Style );
BEGIN
  Assign(style.resWordFont,  "Helvetica 12 bold");
  Assign(style.resIdentFont, "Helvetica 12 bold italic");
  Assign(style.termFont,     "Helvetica 12 bold");
  Assign(style.nonTermFont,  "Helvetica 12");
  Assign(style.tokenFont,    "Monaco 12 bold");
  Assign(style.lineColor,    "black");
  Assign(style.textColor,    "black");
  Assign(style.fillColor,    "white");
  style.radius       := DefaultRadius;
  style.hSep         := DefaultHSep;
  style.vSep         := DefaultVSep;
  style.lineWidth    := DefaultLWidth;
  style.maxHorizCols := DefaultMaxCols;
END GetDefaultStyle;

(* --- Low-Level Track & Bubble Primitives --- *)

PROCEDURE HLine
  ( interp : TclInterp;
    canvas : ARRAY OF CHAR;
    x1, x2 : INTEGER;
    y      : INTEGER;
    style  : Style );
BEGIN
  IF x1 # x2 THEN
    DrawLine(interp, canvas, x1, y, x2, y, style.lineWidth, style.lineColor, arNone);
  END;
END HLine;

PROCEDURE VLine
  ( interp : TclInterp;
    canvas : ARRAY OF CHAR;
    x      : INTEGER;
    y1, y2 : INTEGER;
    style  : Style );
BEGIN
  IF y1 # y2 THEN
    DrawLine(interp, canvas, x, y1, x, y2, style.lineWidth, style.lineColor, arNone);
  END;
END VLine;

PROCEDURE DrawTurn
  ( interp : TclInterp;
    canvas : ARRAY OF CHAR;
    cx, cy : INTEGER;
    dir    : TurnDir;
    style  : Style );
VAR
  r, d           : INTEGER;
  x1, y1, x2, y2 : INTEGER;
  startDeg       : INTEGER;
BEGIN
  r := style.radius;
  d := r * 2;
  CASE dir OF
    tdRightDown, tdUpLeft :
      x1 := cx - d; y1 := cy;
      x2 := cx;     y2 := cy + d;
      startDeg := 0;
  | tdDownRight, tdLeftUp :
      x1 := cx;     y1 := cy - d;
      x2 := cx + d; y2 := cy;
      startDeg := 180;
  | tdRightUp, tdDownLeft :
      x1 := cx - d; y1 := cy - d;
      x2 := cx;     y2 := cy;
      startDeg := 270;
  | tdUpRight, tdLeftDown :
      x1 := cx;     y1 := cy;
      x2 := cx + d; y2 := cy + d;
      startDeg := 90;
  END;
  DrawArc(
    interp, canvas, x1, y1, x2, y2,
    startDeg, 90, style.lineWidth, style.lineColor, arcArc);
END DrawTurn;

PROCEDURE FormatSymbolText
  ( n          : EbnfAst.Node;
    VAR text   : TextStr;
    VAR font   : FontSpec;
    VAR pill   : BOOLEAN;
    VAR italic : BOOLEAN;
    style      : Style );
VAR
  kind    : EbnfAst.NodeKind;
  symKind : EbnfAst.SymbolKind;
  low, hi : TextStr;
BEGIN
  italic := FALSE;
  kind := EbnfAst.KindOf(n);
  IF kind = EbnfAst.nkRange THEN
    EbnfAst.GetName(EbnfAst.FirstChild(n), low);
    EbnfAst.GetName(EbnfAst.SecondChild(n), hi);
    Assign(text, low);
    Append(text, "..");
    Append(text, hi);
    Assign(font, style.tokenFont);
    pill := TRUE;
    RETURN;
  END;

  EbnfAst.GetName(n, text);
  symKind := EbnfAst.GetSymbolKind(n);
  CASE symKind OF
    EbnfAst.skResWord :
      Assign(font, style.resWordFont);
      pill := TRUE;
  | EbnfAst.skResIdent :
      Assign(font, style.resIdentFont);
      pill := TRUE;
      italic := TRUE;
  | EbnfAst.skTerminal :
      Assign(font, style.termFont);
      pill := TRUE;
  | EbnfAst.skNonTerminal :
      Assign(font, style.nonTermFont);
      pill := FALSE;
  | EbnfAst.skCharToken,
    EbnfAst.skOpToken :
      Assign(font, style.tokenFont);
      pill := TRUE;
  END;
END FormatSymbolText;

PROCEDURE MeasureBubble
  ( interp  : TclInterp;
    n       : EbnfAst.Node;
    style   : Style;
    VAR box : Box );
VAR
  text         : TextStr;
  font         : FontSpec;
  pill, italic : BOOLEAN;
  tw, th, half : INTEGER;
BEGIN
  FormatSymbolText(n, text, font, pill, italic, style);
  tw := TextWidth(interp, font, text);
  th := FontLineSpace(interp, font);
  box.w := tw + (PadLeftRight * 2);
  IF pill AND (box.w < th + (PadTopBottom * 2)) THEN
    box.w := th + (PadTopBottom * 2);
  END;
  half := (th DIV 2) + PadTopBottom;
  box.top := -half;
  box.bottom := half;
END MeasureBubble;

PROCEDURE DrawBubble
  ( interp : TclInterp;
    canvas : ARRAY OF CHAR;
    n      : EbnfAst.Node;
    x, y   : INTEGER;
    style  : Style;
    box    : Box );
VAR
  text         : TextStr;
  font         : FontSpec;
  pill, italic : BOOLEAN;
  h, r         : INTEGER;
  x1, y1       : INTEGER;
  x2, y2       : INTEGER;
  tx, ty       : INTEGER;
  ch           : CHAR;
BEGIN
  FormatSymbolText(n, text, font, pill, italic, style);
  x1 := x;
  y1 := y + box.top;
  x2 := x + box.w;
  y2 := y + box.bottom;

  IF NOT pill THEN
    DrawRect(
      interp, canvas, x1, y1, x2, y2,
      style.lineWidth, style.fillColor, style.lineColor);
  ELSE
    h := y2 - y1;
    r := h DIV 2;
    IF box.w <= h THEN
      DrawOval(
        interp, canvas, x1, y1, x2, y2,
        style.lineWidth, style.fillColor, style.lineColor);
    ELSE
      DrawRect(
        interp, canvas, x1 + r, y1, x2 - r, y2,
        0, style.fillColor, style.fillColor);
      DrawArc(
        interp, canvas, x1, y1, x1 + h, y2,
        90, 180, style.lineWidth, style.lineColor, arcChord);
      DrawArc(
        interp, canvas, x2 - h, y1, x2, y2,
        270, 180, style.lineWidth, style.lineColor, arcChord);
      HLine(interp, canvas, x1 + r, x2 - r, y1, style);
      HLine(interp, canvas, x1 + r, x2 - r, y2, style);
    END;
  END;

  (* Optical baseline & slant adjustments matching syntax_diagrams.tcl *)
  tx := x + (box.w DIV 2);
  ty := y;
  IF pill THEN
    ty := ty + (style.lineWidth DIV 2);
  END;
  IF italic THEN
    DEC(tx);
  END;
  IF Length(text) = 1 THEN
    ch := text[0];
    IF (ch = '(') OR (ch = ')') OR (ch = '[') OR (ch = ']') OR
       (ch = '{') OR (ch = '}') OR (ch = '_') THEN
      DEC(ty);
    ELSIF ch = '*' THEN
      INC(ty);
    END;
  END;

  DrawText(interp, canvas, tx, ty, text, font, style.textColor, anCenter);
END DrawBubble;

(* --- Pass 1: Recursive Bounding-Box Measurement --- *)

PROCEDURE MeasureNode
  ( interp  : TclInterp;
    n       : EbnfAst.Node;
    style   : Style;
    VAR box : Box );
FORWARD;

PROCEDURE IsTightSeparator ( n : EbnfAst.Node ) : BOOLEAN;
VAR
  txt : TextStr;
  ch  : CHAR;
BEGIN
  IF (n = NIL) OR (EbnfAst.KindOf(n) # EbnfAst.nkSymbol) THEN
    RETURN FALSE;
  END;
  EbnfAst.GetName(n, txt);
  IF Length(txt) # 1 THEN
    RETURN FALSE;
  END;
  ch := txt[0];
  RETURN (ch = '.') OR (ch = ',') OR (ch = ';') OR (ch = '|') OR (ch = "'");
END IsTightSeparator;

PROCEDURE IsOptionalStackRow ( n : EbnfAst.Node ) : BOOLEAN;
VAR
  k : EbnfAst.NodeKind;
BEGIN
  IF n = NIL THEN
    RETURN FALSE;
  END;
  k := EbnfAst.KindOf(n);
  RETURN (k = EbnfAst.nkOpt) OR (k = EbnfAst.nkOptX);
END IsOptionalStackRow;

PROCEDURE MeasureLine
  ( interp  : TclInterp;
    n       : EbnfAst.Node;
    style   : Style;
    VAR box : Box );
VAR
  count, i : CARDINAL;
  cbox     : Box;
BEGIN
  box.w := 0;
  box.top := 0;
  box.bottom := 0;
  count := EbnfAst.ChildCount(n);
  IF count = 0 THEN
    box.w := style.hSep;
    RETURN;
  END;

  FOR i := 0 TO count - 1 DO
    MeasureNode(interp, EbnfAst.ChildAt(n, i), style, cbox);
    IF i > 0 THEN
      box.w := box.w + style.hSep;
    END;
    box.w := box.w + cbox.w;
    IF cbox.top < box.top THEN
      box.top := cbox.top;
    END;
    IF cbox.bottom > box.bottom THEN
      box.bottom := cbox.bottom;
    END;
  END;
END MeasureLine;

PROCEDURE MeasureStack
  ( interp  : TclInterp;
    n       : EbnfAst.Node;
    style   : Style;
    VAR box : Box );
VAR
  count, i  : CARDINAL;
  cbox      : Box;
  sep, btm  : INTEGER;
  enterY    : INTEGER;
  rowW      : INTEGER;
  hasBypass : BOOLEAN;
  child     : EbnfAst.Node;
BEGIN
  box.w := 0;
  box.top := 0;
  box.bottom := 0;
  count := EbnfAst.ChildCount(n);
  IF count = 0 THEN
    RETURN;
  END;

  sep := style.vSep * 2;
  btm := 0;
  hasBypass := FALSE;

  FOR i := 0 TO count - 1 DO
    child := EbnfAst.ChildAt(n, i);
    IF (i > 0) AND IsOptionalStackRow(child) THEN
      hasBypass := TRUE;
      MeasureNode(interp, EbnfAst.FirstChild(child), style, cbox);
    ELSE
      hasBypass := FALSE;
      MeasureNode(interp, child, style, cbox);
    END;

    IF i = 0 THEN
      box.top := cbox.top;
      btm := cbox.bottom;
      box.w := cbox.w;
    ELSE
      enterY := btm - cbox.top + (sep * 2) + 2;
      btm := enterY + cbox.bottom;
      rowW := sep + cbox.w;
      IF rowW > box.w THEN
        box.w := rowW;
      END;
    END;
  END;

  IF hasBypass THEN
    btm := btm + sep + 1;
    box.w := box.w + (style.radius * 2);
  END;
  box.bottom := btm;
END MeasureStack;

PROCEDURE MeasureOr
  ( interp  : TclInterp;
    n       : EbnfAst.Node;
    style   : Style;
    VAR box : Box );
VAR
  count, i  : CARDINAL;
  sep, vsep : INTEGER;
  mxw, w    : INTEGER;
  btm, dy   : INTEGER;
  cbox      : Box;
BEGIN
  box.w := 0;
  box.top := 0;
  box.bottom := 0;
  count := EbnfAst.ChildCount(n);
  IF count = 0 THEN
    RETURN;
  END;

  sep := style.vSep;
  vsep := sep DIV 2;
  mxw := 0;
  btm := 0;

  FOR i := 0 TO count - 1 DO
    MeasureNode(interp, EbnfAst.ChildAt(n, i), style, cbox);
    w := cbox.w;
    IF i > 0 THEN
      w := w + OrArrowSpace;
    END;
    IF w > mxw THEN
      mxw := w;
    END;
    IF i = 0 THEN
      box.top := cbox.top;
      btm := cbox.bottom;
    ELSE
      dy := btm - cbox.top + vsep;
      IF dy < 2 * sep THEN
        dy := 2 * sep;
      END;
      btm := dy + cbox.bottom;
    END;
  END;

  box.w := mxw + (sep * 4);
  box.bottom := btm;
END MeasureOr;

PROCEDURE MeasureHorizOr
  ( interp  : TclInterp;
    n       : EbnfAst.Node;
    style   : Style;
    VAR box : Box );
VAR
  count, i   : CARDINAL;
  cols, rows : CARDINAL;
  cbox       : Box;
  maxW, maxH : INTEGER;
  r, rowH    : INTEGER;
BEGIN
  box.w := 0;
  box.top := 0;
  box.bottom := 0;
  count := EbnfAst.ChildCount(n);
  IF count = 0 THEN
    RETURN;
  END;

  cols := VAL(CARDINAL, style.maxHorizCols);
  IF (cols = 0) OR (count < cols) THEN
    cols := count;
  END;
  rows := (count + cols - 1) DIV cols;

  maxW := 0;
  maxH := 0;
  FOR i := 0 TO count - 1 DO
    MeasureNode(interp, EbnfAst.ChildAt(n, i), style, cbox);
    IF cbox.w > maxW THEN
      maxW := cbox.w;
    END;
    IF (cbox.bottom - cbox.top) > maxH THEN
      maxH := cbox.bottom - cbox.top;
    END;
  END;

  r := style.radius;
  box.w := (VAL(INTEGER, cols) * maxW) +
           ((VAL(INTEGER, cols) - 1) * style.hSep) +
           (r * 4);

  rowH := maxH + (style.vSep * 2) + (r * 2);
  box.top := -r;
  box.bottom := (VAL(INTEGER, rows) * rowH) - r;
END MeasureHorizOr;

PROCEDURE MeasureLoop
  ( interp  : TclInterp;
    n       : EbnfAst.Node;
    style   : Style;
    VAR box : Box );
VAR
  fwd, back  : EbnfAst.Node;
  fbox, bbox : Box;
  vsep, dy   : INTEGER;
  innerW     : INTEGER;
BEGIN
  fwd := EbnfAst.FirstChild(n);
  back := EbnfAst.SecondChild(n);
  vsep := style.vSep;
  IF IsTightSeparator(back) THEN
    vsep := 0;
  ELSIF (back = NIL) OR (EbnfAst.KindOf(back) = EbnfAst.nkBypass) THEN
    vsep := vsep DIV 2;
  END;

  MeasureNode(interp, fwd, style, fbox);
  MeasureNode(interp, back, style, bbox);

  dy := fbox.bottom - bbox.top + vsep;
  innerW := fbox.w;
  IF bbox.w > innerW THEN
    innerW := bbox.w;
  END;

  box.w := style.hSep + innerW + style.radius;
  box.top := fbox.top;
  box.bottom := dy + bbox.bottom;
END MeasureLoop;

PROCEDURE MeasureOptWrapper
  ( interp      : TclInterp;
    n           : EbnfAst.Node;
    onMainTrack : BOOLEAN;
    style       : Style;
    VAR box     : Box );
VAR
  body          : EbnfAst.Node;
  b0, b1        : Box;
  sep, vsep     : INTEGER;
  mxw, w1, dy   : INTEGER;
BEGIN
  body := EbnfAst.FirstChild(n);
  IF onMainTrack THEN
    MeasureNode(interp, body, style, b0);
    b1.w := 1;
    b1.top := 0;
    b1.bottom := 0;
  ELSE
    b0.w := 1;
    b0.top := 0;
    b0.bottom := 0;
    MeasureNode(interp, body, style, b1);
  END;

  sep := style.vSep;
  vsep := sep DIV 2;
  mxw := b0.w;
  w1 := b1.w + OrArrowSpace;
  IF w1 > mxw THEN
    mxw := w1;
  END;

  dy := b0.bottom - b1.top + vsep;
  IF dy < 2 * sep THEN
    dy := 2 * sep;
  END;

  box.w := mxw + (sep * 4);
  box.top := b0.top;
  box.bottom := dy + b1.bottom;
END MeasureOptWrapper;

PROCEDURE MeasureNode
  ( interp  : TclInterp;
    n       : EbnfAst.Node;
    style   : Style;
    VAR box : Box );
BEGIN
  IF n = NIL THEN
    box.w := 1;
    box.top := 0;
    box.bottom := 0;
    RETURN;
  END;

  CASE EbnfAst.KindOf(n) OF
    EbnfAst.nkBypass :
      box.w := 1;
      box.top := 0;
      box.bottom := 0;
  | EbnfAst.nkSymbol,
    EbnfAst.nkRange :
      MeasureBubble(interp, n, style, box);
  | EbnfAst.nkLine :
      MeasureLine(interp, n, style, box);
  | EbnfAst.nkStack :
      MeasureStack(interp, n, style, box);
  | EbnfAst.nkOr :
      MeasureOr(interp, n, style, box);
  | EbnfAst.nkHorizOr :
      MeasureHorizOr(interp, n, style, box);
  | EbnfAst.nkOpt :
      MeasureOptWrapper(interp, n, FALSE, style, box);
  | EbnfAst.nkOptX :
      MeasureOptWrapper(interp, n, TRUE, style, box);
  | EbnfAst.nkLoop :
      MeasureLoop(interp, n, style, box);
  ELSE
    box.w := 1;
    box.top := 0;
    box.bottom := 0;
  END;
END MeasureNode;

(* --- Pass 2: Recursive Track & Bubble Drawing --- *)

PROCEDURE DrawNode
  ( interp : TclInterp;
    canvas : ARRAY OF CHAR;
    n      : EbnfAst.Node;
    x, y   : INTEGER;
    style  : Style;
    box    : Box );
FORWARD;

PROCEDURE DrawBullet
  ( interp : TclInterp;
    canvas : ARRAY OF CHAR;
    x, y   : INTEGER;
    style  : Style );
VAR
  half : INTEGER;
BEGIN
  half := BulletDiam DIV 2;
  DrawOval(
    interp, canvas,
    x, y - half,
    x + BulletDiam, y + half,
    style.lineWidth, style.fillColor, style.lineColor);
END DrawBullet;

PROCEDURE DrawRightTurnback
  ( interp : TclInterp;
    canvas : ARRAY OF CHAR;
    x      : INTEGER;
    y0, y1 : INTEGER;
    style  : Style );
VAR
  r, xr0, xr1     : INTEGER;
  yr0, yr1, midY  : INTEGER;
BEGIN
  r := style.radius;
  IF y0 + (2 * r) < y1 THEN
    xr0 := x - r;
    xr1 := x + r;
    DrawArc(
      interp, canvas, xr0, y0, xr1, y0 + (2 * r),
      90, -90, style.lineWidth, style.lineColor, arcArc);
    yr0 := y0 + r;
    yr1 := y1 - r;
    IF (yr1 - yr0) > (r * 2) THEN
      midY := (yr0 + yr1) DIV 2;
      DrawLine(interp, canvas, xr1, yr0, xr1, midY, style.lineWidth, style.lineColor, arLast);
      VLine(interp, canvas, xr1, midY, yr1, style);
    ELSE
      VLine(interp, canvas, xr1, yr0, yr1, style);
    END;
    DrawArc(
      interp, canvas, xr0, y1 - (2 * r), xr1, y1,
      0, -90, style.lineWidth, style.lineColor, arcArc);
  ELSE
    r := (y1 - y0) DIV 2;
    DrawArc(
      interp, canvas, x - r, y0, x + r, y1,
      90, -180, style.lineWidth, style.lineColor, arcArc);
  END;
END DrawRightTurnback;

PROCEDURE DrawLeftTurnback
  ( interp : TclInterp;
    canvas : ARRAY OF CHAR;
    x      : INTEGER;
    y0, y1 : INTEGER;
    goDown : BOOLEAN;
    style  : Style );
VAR
  r, xr0, xr1     : INTEGER;
  yr0, yr1, midY  : INTEGER;
BEGIN
  r := style.radius;
  IF y0 + (2 * r) < y1 THEN
    xr0 := x - r;
    xr1 := x + r;
    DrawArc(
      interp, canvas, xr0, y0, xr1, y0 + (2 * r),
      90, 90, style.lineWidth, style.lineColor, arcArc);
    yr0 := y0 + r;
    yr1 := y1 - r;
    IF (yr1 - yr0) > (r * 3) THEN
      midY := (yr0 + yr1) DIV 2;
      IF goDown THEN
        DrawLine(interp, canvas, xr0, yr0, xr0, midY, style.lineWidth, style.lineColor, arLast);
        VLine(interp, canvas, xr0, midY, yr1, style);
      ELSE
        DrawLine(interp, canvas, xr0, yr1, xr0, midY, style.lineWidth, style.lineColor, arLast);
        VLine(interp, canvas, xr0, midY, yr0, style);
      END;
    ELSE
      VLine(interp, canvas, xr0, yr0, yr1, style);
    END;
    DrawArc(
      interp, canvas, xr0, y1 - (2 * r), xr1, y1,
      180, 90, style.lineWidth, style.lineColor, arcArc);
  ELSE
    r := (y1 - y0) DIV 2;
    DrawArc(
      interp, canvas, x - r, y0, x + r, y1,
      90, 180, style.lineWidth, style.lineColor, arcArc);
  END;
END DrawLeftTurnback;

PROCEDURE DrawLineNode
  ( interp : TclInterp;
    canvas : ARRAY OF CHAR;
    n      : EbnfAst.Node;
    x, y   : INTEGER;
    style  : Style );
VAR
  count, i : CARDINAL;
  curX, xn : INTEGER;
  cbox     : Box;
  child    : EbnfAst.Node;
BEGIN
  count := EbnfAst.ChildCount(n);
  IF count = 0 THEN
    DrawLine(interp, canvas, x, y, x + style.hSep, y, style.lineWidth, style.lineColor, arLast);
    HLine(interp, canvas, x + style.hSep, x + (style.hSep * 2), y, style);
    RETURN;
  END;

  curX := x;
  FOR i := 0 TO count - 1 DO
    child := EbnfAst.ChildAt(n, i);
    MeasureNode(interp, child, style, cbox);
    IF i > 0 THEN
      xn := curX + style.hSep;
      DrawLine(interp, canvas, curX - 1, y, xn, y, style.lineWidth, style.lineColor, arLast);
      curX := xn;
    END;
    DrawNode(interp, canvas, child, curX, y, style, cbox);
    curX := curX + cbox.w;
  END;
END DrawLineNode;

PROCEDURE DrawBackwardsNode
  ( interp : TclInterp;
    canvas : ARRAY OF CHAR;
    n      : EbnfAst.Node;
    x, y   : INTEGER;
    style  : Style;
    box    : Box );
VAR
  count, idx : CARDINAL;
  curX, xn   : INTEGER;
  cbox       : Box;
  child      : EbnfAst.Node;
BEGIN
  IF (n = NIL) OR (EbnfAst.KindOf(n) = EbnfAst.nkBypass) THEN
    HLine(interp, canvas, x, x + box.w, y, style);
    RETURN;
  END;

  IF EbnfAst.KindOf(n) # EbnfAst.nkLine THEN
    DrawNode(interp, canvas, n, x, y, style, box);
    RETURN;
  END;

  count := EbnfAst.ChildCount(n);
  IF count = 0 THEN
    HLine(interp, canvas, x, x + style.hSep, y, style);
    RETURN;
  END;

  curX := x;
  idx := count;
  WHILE idx > 0 DO
    DEC(idx);
    child := EbnfAst.ChildAt(n, idx);
    MeasureNode(interp, child, style, cbox);
    IF idx < count - 1 THEN
      xn := curX + style.hSep;
      DrawLine(interp, canvas, curX, y, xn, y, style.lineWidth, style.lineColor, arFirst);
      curX := xn;
    END;
    DrawNode(interp, canvas, child, curX, y, style, cbox);
    curX := curX + cbox.w;
  END;
END DrawBackwardsNode;

PROCEDURE DrawOrNode
  ( interp : TclInterp;
    canvas : ARRAY OF CHAR;
    n      : EbnfAst.Node;
    x, y   : INTEGER;
    style  : Style;
    box    : Box );
VAR
  count, i     : CARDINAL;
  sep, vsep    : INTEGER;
  x1, x2, x3   : INTEGER;
  x4, x5, mxw  : INTEGER;
  xc, dx, dy   : INTEGER;
  btm          : INTEGER;
  cbox         : Box;
  child        : EbnfAst.Node;
  arrow        : ArrowStyle;
BEGIN
  count := EbnfAst.ChildCount(n);
  IF count = 0 THEN
    RETURN;
  END;

  sep  := style.vSep;
  vsep := sep DIV 2;
  x1   := x + sep;
  x2   := x + (sep * 2);
  x5   := x + box.w;
  x4   := x5 - sep;
  x3   := x4 - sep;
  mxw  := x3 - x2;
  xc   := x2 + (mxw DIV 2);

  btm := y;
  FOR i := 0 TO count - 1 DO
    child := EbnfAst.ChildAt(n, i);
    MeasureNode(interp, child, style, cbox);
    dx := x2 + ((mxw - cbox.w) DIV 2);
    IF (cbox.w > 10) AND (dx > x2 + 10) THEN
      dx := x2 + 10;
    END;

    IF i = 0 THEN
      IF dx > x2 THEN
        arrow := arLast;
      ELSE
        arrow := arNone;
      END;
      DrawLine(interp, canvas, x, y, dx, y, style.lineWidth, style.lineColor, arrow);
      DrawNode(interp, canvas, child, dx, y, style, cbox);
      HLine(interp, canvas, dx + cbox.w, x5 + 1, y, style);
      DrawArc(
        interp, canvas, x - sep, y, x + sep, y + (sep * 2),
        90, -90, style.lineWidth, style.lineColor, arcArc);
      btm := y + cbox.bottom;
    ELSE
      dy := btm - cbox.top + vsep;
      IF dy < y + (2 * sep) THEN
        dy := y + (2 * sep);
      END;
      IF dx > x2 THEN
        DrawLine(interp, canvas, x2, dy, dx, dy, style.lineWidth, style.lineColor, arLast);
        IF dx < xc - 2 THEN
          arrow := arLast;
        ELSE
          arrow := arNone;
        END;
        DrawLine(interp, canvas, dx + cbox.w, dy, x3, dy, style.lineWidth, style.lineColor, arrow);
      END;
      DrawNode(interp, canvas, child, dx, dy, style, cbox);
      DrawArc(
        interp, canvas, x1, dy - (2 * sep), x1 + (2 * sep), dy,
        180, 90, style.lineWidth, style.lineColor, arcArc);
      DrawArc(
        interp, canvas, x3 - sep, dy - (2 * sep), x4, dy,
        270, 90, style.lineWidth, style.lineColor, arcArc);
      IF i = count - 1 THEN
        DrawArc(
          interp, canvas, x4, y, x4 + (2 * sep), y + (2 * sep),
          180, -90, style.lineWidth, style.lineColor, arcArc);
        VLine(interp, canvas, x1, dy - sep, y + sep, style);
        VLine(interp, canvas, x4, dy - sep, y + sep, style);
      END;
      btm := dy + cbox.bottom;
    END;
  END;
END DrawOrNode;

PROCEDURE DrawOptWrapperNode
  ( interp      : TclInterp;
    canvas      : ARRAY OF CHAR;
    n           : EbnfAst.Node;
    onMainTrack : BOOLEAN;
    x, y        : INTEGER;
    style       : Style;
    box         : Box );
VAR
  body          : EbnfAst.Node;
  b0, b1        : Box;
  sep, vsep     : INTEGER;
  x1, x2, x3    : INTEGER;
  x4, x5, mxw   : INTEGER;
  xc, dx0, dx1  : INTEGER;
  dy            : INTEGER;
  arrow         : ArrowStyle;
BEGIN
  body := EbnfAst.FirstChild(n);
  IF onMainTrack THEN
    MeasureNode(interp, body, style, b0);
    b1.w := 1;
    b1.top := 0;
    b1.bottom := 0;
  ELSE
    b0.w := 1;
    b0.top := 0;
    b0.bottom := 0;
    MeasureNode(interp, body, style, b1);
  END;

  sep  := style.vSep;
  vsep := sep DIV 2;
  x1   := x + sep;
  x2   := x + (sep * 2);
  x5   := x + box.w;
  x4   := x5 - sep;
  x3   := x4 - sep;
  mxw  := x3 - x2;
  xc   := x2 + (mxw DIV 2);

  (* Top main-track branch *)
  dx0 := x2 + ((mxw - b0.w) DIV 2);
  IF (b0.w > 10) AND (dx0 > x2 + 10) THEN
    dx0 := x2 + 10;
  END;
  IF dx0 > x2 THEN
    arrow := arLast;
  ELSE
    arrow := arNone;
  END;
  DrawLine(interp, canvas, x, y, dx0, y, style.lineWidth, style.lineColor, arrow);
  IF onMainTrack THEN
    DrawNode(interp, canvas, body, dx0, y, style, b0);
  ELSE
    HLine(interp, canvas, dx0, dx0 + b0.w, y, style);
  END;
  HLine(interp, canvas, dx0 + b0.w, x5 + 1, y, style);
  DrawArc(
    interp, canvas, x - sep, y, x + sep, y + (sep * 2),
    90, -90, style.lineWidth, style.lineColor, arcArc);

  (* Bottom optional branch *)
  dx1 := x2 + ((mxw - b1.w) DIV 2);
  IF (b1.w > 10) AND (dx1 > x2 + 10) THEN
    dx1 := x2 + 10;
  END;
  dy := y + b0.bottom - b1.top + vsep;
  IF dy < y + (2 * sep) THEN
    dy := y + (2 * sep);
  END;
  IF dx1 > x2 THEN
    DrawLine(interp, canvas, x2, dy, dx1, dy, style.lineWidth, style.lineColor, arLast);
    IF dx1 < xc - 2 THEN
      arrow := arLast;
    ELSE
      arrow := arNone;
    END;
    DrawLine(interp, canvas, dx1 + b1.w, dy, x3, dy, style.lineWidth, style.lineColor, arrow);
  END;
  IF onMainTrack THEN
    HLine(interp, canvas, dx1, dx1 + b1.w, dy, style);
  ELSE
    DrawNode(interp, canvas, body, dx1, dy, style, b1);
  END;
  DrawArc(
    interp, canvas, x1, dy - (2 * sep), x1 + (2 * sep), dy,
    180, 90, style.lineWidth, style.lineColor, arcArc);
  DrawArc(
    interp, canvas, x3 - sep, dy - (2 * sep), x4, dy,
    270, 90, style.lineWidth, style.lineColor, arcArc);
  DrawArc(
    interp, canvas, x4, y, x4 + (2 * sep), y + (2 * sep),
    180, -90, style.lineWidth, style.lineColor, arcArc);
  VLine(interp, canvas, x1, dy - sep, y + sep, style);
  VLine(interp, canvas, x4, dy - sep, y + sep, style);
END DrawOptWrapperNode;

PROCEDURE DrawHorizOrNode
  ( interp : TclInterp;
    canvas : ARRAY OF CHAR;
    n      : EbnfAst.Node;
    x, y   : INTEGER;
    style  : Style;
    box    : Box );
VAR
  count, i     : CARDINAL;
  cols, rows   : CARDINAL;
  rIdx, cIdx   : CARDINAL;
  rowStart     : CARDINAL;
  rowEnd       : CARDINAL;
  rowCols      : CARDINAL;
  cbox         : Box;
  child        : EbnfAst.Node;
  maxW, maxH   : INTEGER;
  r, rowH      : INTEGER;
  topY, midY   : INTEGER;
  botY, colX   : INTEGER;
  firstX, lastX: INTEGER;
  bx, by       : INTEGER;
BEGIN
  count := EbnfAst.ChildCount(n);
  IF count = 0 THEN
    RETURN;
  END;

  cols := VAL(CARDINAL, style.maxHorizCols);
  IF (cols = 0) OR (count < cols) THEN
    cols := count;
  END;
  rows := (count + cols - 1) DIV cols;

  maxW := 0;
  maxH := 0;
  FOR i := 0 TO count - 1 DO
    MeasureNode(interp, EbnfAst.ChildAt(n, i), style, cbox);
    IF cbox.w > maxW THEN
      maxW := cbox.w;
    END;
    IF (cbox.bottom - cbox.top) > maxH THEN
      maxH := cbox.bottom - cbox.top;
    END;
  END;

  r := style.radius;
  rowH := maxH + (style.vSep * 2) + (r * 2);

  FOR rIdx := 0 TO rows - 1 DO
    rowStart := rIdx * cols;
    rowEnd := rowStart + cols - 1;
    IF rowEnd >= count THEN
      rowEnd := count - 1;
    END;
    rowCols := rowEnd - rowStart + 1;

    topY := y + (VAL(INTEGER, rIdx) * rowH);
    midY := topY + r + style.vSep + (maxH DIV 2);
    botY := topY + rowH;

    firstX := x + (r * 2) + (maxW DIV 2);
    lastX  := x + (r * 2) + (VAL(INTEGER, rowCols - 1) * (maxW + style.hSep)) + (maxW DIV 2);

    (* Entry into row *)
    IF rIdx = 0 THEN
      HLine(interp, canvas, x, lastX - r, topY, style);
    ELSE
      DrawLeftTurnback(interp, canvas, x + r, topY - r, topY, TRUE, style);
      HLine(interp, canvas, x + r, lastX - r, topY, style);
    END;

    (* Draw each column in this row *)
    FOR cIdx := 0 TO rowCols - 1 DO
      i := rowStart + cIdx;
      child := EbnfAst.ChildAt(n, i);
      MeasureNode(interp, child, style, cbox);
      colX := x + (r * 2) + (VAL(INTEGER, cIdx) * (maxW + style.hSep)) + (maxW DIV 2);

      (* Drop from top bus into bubble *)
      IF cIdx = rowCols - 1 THEN
        DrawTurn(interp, canvas, colX, topY, tdRightDown, style);
        VLine(interp, canvas, colX, topY + r, midY + cbox.top, style);
      ELSE
        VLine(interp, canvas, colX, topY, midY + cbox.top, style);
      END;

      (* Bubble centered on colX *)
      bx := colX - (cbox.w DIV 2);
      by := midY;
      DrawNode(interp, canvas, child, bx, by, style, cbox);

      (* Drop from bubble into bottom bus *)
      IF cIdx = 0 THEN
        VLine(interp, canvas, colX, midY + cbox.bottom, botY - r, style);
        DrawTurn(interp, canvas, colX, botY, tdDownRight, style);
      ELSE
        VLine(interp, canvas, colX, midY + cbox.bottom, botY, style);
      END;
    END;

    (* Bottom bus *)
    IF rIdx < rows - 1 THEN
      HLine(interp, canvas, firstX + r, x + box.w - r, botY, style);
      DrawRightTurnback(interp, canvas, x + box.w - r, botY, botY + r, style);
      HLine(interp, canvas, x + r, x + box.w - r, botY + r, style);
    ELSE
      HLine(interp, canvas, firstX + r, x + box.w, botY, style);
      (* Connect final botY up to baseline y exit on the right *)
      DrawTurn(interp, canvas, x + box.w - r, botY, tdRightUp, style);
      VLine(interp, canvas, x + box.w, y + r, botY - r, style);
      DrawTurn(interp, canvas, x + box.w, y, tdUpRight, style);
    END;
  END;
END DrawHorizOrNode;

PROCEDURE DrawLoopNode
  ( interp : TclInterp;
    canvas : ARRAY OF CHAR;
    n      : EbnfAst.Node;
    x, y   : INTEGER;
    style  : Style;
    box    : Box );
VAR
  fwd, back   : EbnfAst.Node;
  fbox, bbox  : Box;
  sep, vsep   : INTEGER;
  dy, biny    : INTEGER;
  dx, mxx     : INTEGER;
  fx, bx      : INTEGER;
  exitX       : INTEGER;
BEGIN
  fwd := EbnfAst.FirstChild(n);
  back := EbnfAst.SecondChild(n);
  sep := style.hSep;
  vsep := style.vSep;
  IF IsTightSeparator(back) THEN
    vsep := 0;
  ELSIF (back = NIL) OR (EbnfAst.KindOf(back) = EbnfAst.nkBypass) THEN
    vsep := vsep DIV 2;
  END;

  MeasureNode(interp, fwd, style, fbox);
  MeasureNode(interp, back, style, bbox);

  dy := fbox.bottom - bbox.top + vsep;
  biny := y + dy;
  fx := x + sep;
  bx := x + sep;

  IF fbox.w > bbox.w THEN
    dx := (fbox.w - bbox.w) DIV 2;
    DrawNode(interp, canvas, fwd, fx, y, style, fbox);
    DrawBackwardsNode(interp, canvas, back, bx + dx, biny, style, bbox);
    HLine(interp, canvas, bx, bx + dx, biny, style);
    DrawLine(interp, canvas, bx + dx + bbox.w, biny, fx + fbox.w, biny, style.lineWidth, style.lineColor, arFirst);
    mxx := fx + fbox.w;
  ELSIF bbox.w > fbox.w THEN
    dx := (bbox.w - fbox.w) DIV 2;
    DrawNode(interp, canvas, fwd, fx + dx, y, style, fbox);
    DrawLine(interp, canvas, fx, y, fx + dx, y, style.lineWidth, style.lineColor, arLast);
    HLine(interp, canvas, fx + dx + fbox.w, bx + bbox.w, y, style);
    DrawBackwardsNode(interp, canvas, back, bx, biny, style, bbox);
    mxx := bx + bbox.w;
  ELSE
    DrawNode(interp, canvas, fwd, fx, y, style, fbox);
    DrawBackwardsNode(interp, canvas, back, bx, biny, style, bbox);
    mxx := fx + fbox.w;
  END;

  HLine(interp, canvas, x, fx, y, style);
  DrawLeftTurnback(interp, canvas, fx, y, biny, FALSE, style);
  DrawRightTurnback(interp, canvas, mxx, y, biny, style);
  exitX := mxx + style.radius;
  HLine(interp, canvas, mxx, exitX, y, style);
END DrawLoopNode;

PROCEDURE DrawStackNode
  ( interp : TclInterp;
    canvas : ARRAY OF CHAR;
    n      : EbnfAst.Node;
    x, y   : INTEGER;
    style  : Style;
    box    : Box );
VAR
  count, i      : CARDINAL;
  sep, r        : INTEGER;
  btm           : INTEGER;
  exitX, exitY  : INTEGER;
  enterX, enterY: INTEGER;
  backY, fwdY   : INTEGER;
  e2, e3, emid  : INTEGER;
  midY, halfX   : INTEGER;
  descX         : INTEGER;
  bypassX       : INTEGER;
  bypassY       : INTEGER;
  nextBypassY   : INTEGER;
  isOpt         : BOOLEAN;
  cbox          : Box;
  child, body   : EbnfAst.Node;
BEGIN
  count := EbnfAst.ChildCount(n);
  IF count = 0 THEN
    RETURN;
  END;

  sep := style.vSep * 2;
  r := style.radius;
  btm := y;
  exitX := x;
  exitY := y;
  bypassX := x;
  nextBypassY := 0;
  isOpt := FALSE;

  FOR i := 0 TO count - 1 DO
    bypassY := nextBypassY;
    child := EbnfAst.ChildAt(n, i);
    IF (i > 0) AND IsOptionalStackRow(child) THEN
      isOpt := TRUE;
      body := EbnfAst.FirstChild(child);
    ELSE
      isOpt := FALSE;
      nextBypassY := 0;
      body := child;
    END;

    MeasureNode(interp, body, style, cbox);
    IF i = 0 THEN
      DrawNode(interp, canvas, body, x, y, style, cbox);
      btm := y + cbox.bottom;
      exitX := x + cbox.w;
      exitY := y;
    ELSE
      enterY := btm - cbox.top + (sep * 2) + 2;
      IF isOpt THEN
        nextBypassY := enterY - r;
      END;
      enterX := x + sep;
      backY := btm + sep + 1;

      IF bypassY > 0 THEN
        midY := (bypassY + r + backY) DIV 2;
        DrawLine(interp, canvas, bypassX, bypassY, bypassX, midY, style.lineWidth, style.lineColor, arLast);
        VLine(interp, canvas, bypassX, midY, backY + r, style);
      END;

      DrawNode(interp, canvas, body, enterX, enterY, style, cbox);
      e2 := exitX + sep;
      HLine(interp, canvas, exitX, e2, exitY, style);
      DrawRightTurnback(interp, canvas, e2, exitY, backY, style);

      e3 := enterX - sep;
      bypassX := e3 - r;
      emid := (e2 + e3) DIV 2;
      DrawLine(interp, canvas, e2, backY, emid, backY, style.lineWidth, style.lineColor, arLast);
      HLine(interp, canvas, emid, e3, backY, style);

      DrawLeftTurnback(interp, canvas, e3, backY, enterY, TRUE, style);
      DrawLine(interp, canvas, e3, enterY, enterX, enterY, style.lineWidth, style.lineColor, arLast);

      exitX := enterX + cbox.w;
      exitY := enterY;
      btm := enterY + cbox.bottom;
    END;
  END;

  IF isOpt THEN
    fwdY := btm + sep + 1;
    midY := (nextBypassY + r + fwdY) DIV 2;
    descX := exitX + r;
    DrawLine(interp, canvas, bypassX, nextBypassY, bypassX, midY, style.lineWidth, style.lineColor, arLast);
    VLine(interp, canvas, bypassX, midY, fwdY - r, style);
    DrawArc(
      interp, canvas, bypassX, fwdY - (2 * r), bypassX + (2 * r), fwdY,
      180, 90, style.lineWidth, style.lineColor, arcArc);
    DrawArc(
      interp, canvas, exitX - r, exitY, descX, exitY + (2 * r),
      90, -90, style.lineWidth, style.lineColor, arcArc);
    DrawArc(
      interp, canvas, descX, fwdY - (2 * r), descX + (2 * r), fwdY,
      180, 90, style.lineWidth, style.lineColor, arcArc);
    exitX := exitX + (2 * r);
    halfX := (exitX + x) DIV 2;
    DrawLine(interp, canvas, bypassX + r, fwdY, halfX, fwdY, style.lineWidth, style.lineColor, arLast);
    HLine(interp, canvas, halfX, exitX, fwdY, style);
    DrawLine(interp, canvas, descX, exitY + r, descX, fwdY - r, style.lineWidth, style.lineColor, arLast);
    exitY := fwdY;
  END;

  IF exitY > y THEN
    DrawTurn(interp, canvas, exitX, exitY, tdRightUp, style);
    VLine(interp, canvas, exitX + r, y + r, exitY - r, style);
    DrawTurn(interp, canvas, exitX + r, y, tdUpRight, style);
    HLine(interp, canvas, exitX + r, x + box.w, y, style);
  END;
END DrawStackNode;

PROCEDURE DrawNode
  ( interp : TclInterp;
    canvas : ARRAY OF CHAR;
    n      : EbnfAst.Node;
    x, y   : INTEGER;
    style  : Style;
    box    : Box );
BEGIN
  IF n = NIL THEN
    HLine(interp, canvas, x, x + 1, y, style);
    RETURN;
  END;

  CASE EbnfAst.KindOf(n) OF
    EbnfAst.nkBypass :
      HLine(interp, canvas, x, x + 1, y, style);
  | EbnfAst.nkSymbol,
    EbnfAst.nkRange :
      DrawBubble(interp, canvas, n, x, y, style, box);
  | EbnfAst.nkLine :
      DrawLineNode(interp, canvas, n, x, y, style);
  | EbnfAst.nkStack :
      DrawStackNode(interp, canvas, n, x, y, style, box);
  | EbnfAst.nkOr :
      DrawOrNode(interp, canvas, n, x, y, style, box);
  | EbnfAst.nkHorizOr :
      DrawHorizOrNode(interp, canvas, n, x, y, style, box);
  | EbnfAst.nkOpt :
      DrawOptWrapperNode(interp, canvas, n, FALSE, x, y, style, box);
  | EbnfAst.nkOptX :
      DrawOptWrapperNode(interp, canvas, n, TRUE, x, y, style, box);
  | EbnfAst.nkLoop :
      DrawLoopNode(interp, canvas, n, x, y, style, box);
  ELSE
    HLine(interp, canvas, x, x + 1, y, style);
  END;
END DrawNode;

(* --- Production & Grammar Rendering Entry Points --- *)

PROCEDURE RenderProdBody
  ( interp     : TclInterp;
    canvasPath : ARRAY OF CHAR;
    prod       : EbnfAst.Node;
    style      : Style );
VAR
  body        : EbnfAst.Node;
  box         : Box;
  startX      : INTEGER;
  startY      : INTEGER;
  bodyX       : INTEGER;
  endBulletX  : INTEGER;
BEGIN
  ClearCanvas(interp, canvasPath);
  body := EbnfAst.FirstChild(prod);
  MeasureNode(interp, body, style, box);

  startX := DiagramMargin;
  startY := DiagramMargin - box.top;

  (* Leading bullet -> track -> body -> track -> trailing bullet *)
  DrawBullet(interp, canvasPath, startX, startY, style);
  bodyX := startX + BulletDiam + style.hSep;
  DrawLine(
    interp, canvasPath,
    startX + BulletDiam - 1, startY, bodyX, startY,
    style.lineWidth, style.lineColor, arLast);

  DrawNode(interp, canvasPath, body, bodyX, startY, style, box);

  endBulletX := bodyX + box.w + style.hSep;
  DrawLine(
    interp, canvasPath,
    bodyX + box.w - 1, startY, endBulletX, startY,
    style.lineWidth, style.lineColor, arLast);
  DrawBullet(interp, canvasPath, endBulletX, startY, style);

  UpdateIdleTasks(interp);
END RenderProdBody;

PROCEDURE DrawProduction
  ( interp     : TclInterp;
    canvasPath : ARRAY OF CHAR;
    ast        : EbnfAst.Node;
    ruleName   : ARRAY OF CHAR;
    style      : Style ) : Status;
VAR
  prod : EbnfAst.Node;
BEGIN
  IF ast = NIL THEN
    RETURN stEmptyAst;
  END;
  IF EbnfAst.KindOf(ast) = EbnfAst.nkProduction THEN
    prod := ast;
  ELSE
    prod := EbnfAst.FindProduction(ast, ruleName);
  END;
  IF prod = NIL THEN
    RETURN stRuleNotFound;
  END;

  RenderProdBody(interp, canvasPath, prod, style);
  RETURN stSuccess;
END DrawProduction;

PROCEDURE ExportSingleProdPS
  ( interp     : TclInterp;
    canvasPath : ARRAY OF CHAR;
    prod       : EbnfAst.Node;
    outFile    : ARRAY OF CHAR;
    style      : Style ) : Status;
VAR
  x1, y1, x2, y2 : INTEGER;
BEGIN
  RenderProdBody(interp, canvasPath, prod, style);
  CanvasBBoxAll(interp, canvasPath, x1, y1, x2, y2);
  IF NOT SavePostScript(
    interp, canvasPath, outFile,
    x1 - 2, y1 - 2, (x2 - x1) + 4, (y2 - y1) + 4) THEN
    RETURN stFileError;
  END;
  RETURN stSuccess;
END ExportSingleProdPS;

PROCEDURE ExportProductionPS
  ( interp     : TclInterp;
    canvasPath : ARRAY OF CHAR;
    ast        : EbnfAst.Node;
    ruleName   : ARRAY OF CHAR;
    outFile    : ARRAY OF CHAR;
    style      : Style ) : Status;
VAR
  prod : EbnfAst.Node;
BEGIN
  IF ast = NIL THEN
    RETURN stEmptyAst;
  END;
  IF EbnfAst.KindOf(ast) = EbnfAst.nkProduction THEN
    prod := ast;
  ELSE
    prod := EbnfAst.FindProduction(ast, ruleName);
  END;
  IF prod = NIL THEN
    RETURN stRuleNotFound;
  END;

  RETURN ExportSingleProdPS(interp, canvasPath, prod, outFile, style);
END ExportProductionPS;

PROCEDURE MatchesFilter
  ( prod   : EbnfAst.Node;
    filter : ProdFilter ) : BOOLEAN;
VAR
  name   : TextStr;
  rflags : EbnfAst.RuleFlags;
  isTerm : BOOLEAN;
BEGIN
  rflags := EbnfAst.GetFlags(prod);
  IF EbnfAst.rfFragment IN rflags THEN
    RETURN FALSE;
  END;
  IF filter = pfAll THEN
    RETURN TRUE;
  END;
  EbnfAst.GetName(prod, name);
  isTerm := (name[0] >= 'A') AND (name[0] <= 'Z');
  IF filter = pfTerminals THEN
    RETURN isTerm;
  ELSE
    RETURN NOT isTerm;
  END;
END MatchesFilter;

PROCEDURE ExportGrammarPS
  ( interp     : TclInterp;
    canvasPath : ARRAY OF CHAR;
    ast        : EbnfAst.Node;
    filter     : ProdFilter;
    outPrefix  : ARRAY OF CHAR;
    style      : Style ) : Status;
VAR
  count, i : CARDINAL;
  prod     : EbnfAst.Node;
  name     : TextStr;
  outFile  : PathStr;
  st       : Status;
BEGIN
  IF ast = NIL THEN
    RETURN stEmptyAst;
  END;
  IF EbnfAst.KindOf(ast) = EbnfAst.nkProduction THEN
    EbnfAst.GetName(ast, name);
    Assign(outFile, outPrefix);
    IF Length(outPrefix) > 0 THEN
      Append(outFile, "-");
    END;
    Append(outFile, name);
    Append(outFile, ".ps");
    RETURN ExportSingleProdPS(interp, canvasPath, ast, outFile, style);
  END;

  count := EbnfAst.ChildCount(ast);
  IF count = 0 THEN
    RETURN stEmptyAst;
  END;

  FOR i := 0 TO count - 1 DO
    prod := EbnfAst.ChildAt(ast, i);
    IF (prod # NIL) AND MatchesFilter(prod, filter) THEN
      EbnfAst.GetName(prod, name);
      Assign(outFile, outPrefix);
      IF Length(outPrefix) > 0 THEN
        Append(outFile, "-");
      END;
      Append(outFile, name);
      Append(outFile, ".ps");
      st := ExportSingleProdPS(interp, canvasPath, prod, outFile, style);
      IF st # stSuccess THEN
        RETURN st;
      END;
    END;
  END;

  RETURN stSuccess;
END ExportGrammarPS;

END Railroad.
