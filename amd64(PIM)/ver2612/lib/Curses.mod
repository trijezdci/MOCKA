(*!m2pim+mocka*)

(* ---------------------------------------------------------------------------
 * MOCKA Modula-2 Curses, Version 1.2
 *
 * Copyright (c) 2010-2026 Benjamin Kowarsch
 *
 * Licensed under the GNU Lesser General Public License Version 2 (LGPL2)
 * ------------------------------------------------------------------------ *)

IMPLEMENTATION MODULE Curses;

FROM SYSTEM IMPORT ADR;
IMPORT curses0;

(* ---------------------------------------------------------------------------
 * ncurses Constants
 * ------------------------------------------------------------------------ *)

CONST
  ERR = -1;

  (* Attribute bitmasks (attr_t) *)
  A_NORMAL    = 000000000H;
  A_UNDERLINE = 000020000H; (* 1 << 17 *)
  A_REVERSE   = 000040000H; (* 1 << 18 *)
  A_BOLD      = 000200000H; (* 1 << 21 *)

  (* Function & navigation key codes returned by wgetch() *)
  KEY_DOWN      = 258; (* 0402 *)
  KEY_UP        = 259; (* 0403 *)
  KEY_LEFT      = 260; (* 0404 *)
  KEY_RIGHT     = 261; (* 0405 *)
  KEY_HOME      = 262; (* 0406 *)
  KEY_BACKSPACE = 263; (* 0407 *)
  KEY_F0        = 264; (* 0410 *)
  KEY_F1        = 265;
  KEY_F2        = 266;
  KEY_F3        = 267;
  KEY_F4        = 268;
  KEY_F5        = 269;
  KEY_F6        = 270;
  KEY_F7        = 271;
  KEY_F8        = 272;
  KEY_F9        = 273;
  KEY_F10       = 274;
  KEY_F11       = 275;
  KEY_F12       = 276;
  KEY_DC        = 330; (* 0512 - Delete character *)
  KEY_NPAGE     = 338; (* 0522 - Page Down *)
  KEY_PPAGE     = 339; (* 0523 - Page Up *)
  KEY_ENTER     = 343; (* 0527 - Enter / Send *)
  KEY_END       = 360; (* 0550 - End *)

(* ---------------------------------------------------------------------------
 * Internal Module State
 * ------------------------------------------------------------------------ *)

VAR
  stdscr      : curses0.Window;
  initialised : BOOLEAN;
  curMode     : Mode;
  curAttr     : CARDINAL32;

(* ---------------------------------------------------------------------------
 * Internal Helpers
 * ------------------------------------------------------------------------ *)

PROCEDURE CheckRes ( res : INTEGER32; VAR status : Status );
BEGIN
  IF res = ERR THEN
    status := Failure;
  ELSE
    status := Success;
  END;
END CheckRes;

PROCEDURE AttrMask ( attr : Attribute ) : CARDINAL32;
BEGIN
  CASE attr OF
    Normal    : RETURN A_NORMAL;
  | Bold      : RETURN A_BOLD;
  | Underline : RETURN A_UNDERLINE;
  | Reverse   : RETURN A_REVERSE;
  END;
END AttrMask;

(* ---------------------------------------------------------------------------
 * Session Initialisation
 * ------------------------------------------------------------------------ *)

PROCEDURE Init ( VAR status : Status );
VAR
  res : INTEGER32;
BEGIN
  IF initialised THEN
    status := AlreadyInitialised;
    RETURN;
  END;

  stdscr := curses0.initscr();
  IF stdscr = NIL THEN
    status := Failure;
    RETURN;
  END;

  (* Default to CBreak mode, matching standard curses expectations *)
  res := curses0.cbreak();
  IF res = ERR THEN
    status := Failure;
    RETURN;
  END;

  initialised := TRUE;
  curMode     := CBreak;
  curAttr     := A_NORMAL;
  status      := Success;
END Init;

(* ---------------------------------------------------------------------------
 * Input Control
 * ------------------------------------------------------------------------ *)

PROCEDURE SetMode ( newMode : Mode; VAR status : Status );
VAR
  res : INTEGER32;
BEGIN
  IF NOT initialised THEN
    status := NotInitialised;
    RETURN;
  END;

  CASE newMode OF
    Cooked :
      res := curses0.noraw();
      IF res # ERR THEN
        res := curses0.nocbreak();
      END;
  | CBreak :
      res := curses0.noraw();
      IF res # ERR THEN
        res := curses0.cbreak();
      END;
  | Raw :
      res := curses0.raw();
  END;

  IF res = ERR THEN
    status := Failure;
  ELSE
    curMode := newMode;
    status  := Success;
  END;
END SetMode;

PROCEDURE mode () : Mode;
BEGIN
  RETURN curMode;
END mode;

PROCEDURE SetEcho ( enable : BOOLEAN; VAR status : Status );
BEGIN
  IF NOT initialised THEN
    status := NotInitialised;
    RETURN;
  END;

  IF enable THEN
    CheckRes(curses0.echo(), status);
  ELSE
    CheckRes(curses0.noecho(), status);
  END;
END SetEcho;

PROCEDURE SetKeypad ( enable : BOOLEAN; VAR status : Status );
BEGIN
  IF NOT initialised THEN
    status := NotInitialised;
    RETURN;
  END;

  CheckRes(curses0.keypad(stdscr, enable), status);
END SetKeypad;

PROCEDURE SetBlocking ( enable : BOOLEAN; VAR status : Status );
BEGIN
  IF NOT initialised THEN
    status := NotInitialised;
    RETURN;
  END;

  (* nodelay takes TRUE for non-blocking, FALSE for blocking *)
  CheckRes(curses0.nodelay(stdscr, NOT enable), status);
END SetBlocking;

(* ---------------------------------------------------------------------------
 * Cursor Appearance
 * ------------------------------------------------------------------------ *)

PROCEDURE SetCursorVisible ( visible : BOOLEAN; VAR status : Status );
BEGIN
  IF NOT initialised THEN
    status := NotInitialised;
    RETURN;
  END;

  IF visible THEN
    CheckRes(curses0.curs_set(1), status);
  ELSE
    CheckRes(curses0.curs_set(0), status);
  END;
END SetCursorVisible;

PROCEDURE SetAttribute ( attr : Attribute; VAR status : Status );
VAR
  res     : INTEGER32;
  newMask : CARDINAL32;
BEGIN
  IF NOT initialised THEN
    status := NotInitialised;
    RETURN;
  END;

  IF curAttr # A_NORMAL THEN
    res := curses0.wattr_off(stdscr, curAttr, NIL);
    IF res = ERR THEN
      status := Failure;
      RETURN;
    END;
  END;

  newMask := AttrMask(attr);
  IF newMask # A_NORMAL THEN
    res := curses0.wattr_on(stdscr, newMask, NIL);
    IF res = ERR THEN
      status := Failure;
      RETURN;
    END;
  END;

  curAttr := newMask;
  status  := Success;
END SetAttribute;

(* ---------------------------------------------------------------------------
 * Extended Key Input
 * ------------------------------------------------------------------------ *)

PROCEDURE GetKey ( VAR key : Key; VAR ch : CHAR; VAR status : Status );
VAR
  c : INTEGER32;
BEGIN
  key := KeyNone;
  ch  := 0C;

  IF NOT initialised THEN
    status := NotInitialised;
    RETURN;
  END;

  c := curses0.wgetch(stdscr);
  IF c = ERR THEN
    status := NoInput;
    RETURN;
  END;

  status := Success;
  CASE c OF
    10, 13, KEY_ENTER   : key := KeyEnter;
  | 27                  : key := KeyEscape;
  | 8, 127, KEY_BACKSPACE : key := KeyBackspace;
  | KEY_UP              : key := KeyUp;
  | KEY_DOWN            : key := KeyDown;
  | KEY_LEFT            : key := KeyLeft;
  | KEY_RIGHT           : key := KeyRight;
  | KEY_HOME            : key := KeyHome;
  | KEY_END             : key := KeyEnd;
  | KEY_PPAGE           : key := KeyPageUp;
  | KEY_NPAGE           : key := KeyPageDown;
  | KEY_DC              : key := KeyDelete;
  | KEY_F1              : key := KeyF1;
  | KEY_F2              : key := KeyF2;
  | KEY_F3              : key := KeyF3;
  | KEY_F4              : key := KeyF4;
  | KEY_F5              : key := KeyF5;
  | KEY_F6              : key := KeyF6;
  | KEY_F7              : key := KeyF7;
  | KEY_F8              : key := KeyF8;
  | KEY_F9              : key := KeyF9;
  | KEY_F10             : key := KeyF10;
  | KEY_F11             : key := KeyF11;
  | KEY_F12             : key := KeyF12;
  ELSE
    IF (c >= 0) AND (c <= 255) THEN
      key := KeyChar;
      ch  := CHR(VAL(CARDINAL, c));
    ELSE
      key := KeyNone;
    END;
  END;
END GetKey;

(* ---------------------------------------------------------------------------
 * Positioning
 * ------------------------------------------------------------------------ *)

PROCEDURE maxRows () : CARDINAL;
VAR
  y : INTEGER32;
BEGIN
  IF NOT initialised THEN
    RETURN 0;
  END;
  y := curses0.getmaxy(stdscr);
  IF y < 0 THEN
    RETURN 0;
  END;
  RETURN VAL(CARDINAL, y);
END maxRows;

PROCEDURE maxCols () : CARDINAL;
VAR
  x : INTEGER32;
BEGIN
  IF NOT initialised THEN
    RETURN 0;
  END;
  x := curses0.getmaxx(stdscr);
  IF x < 0 THEN
    RETURN 0;
  END;
  RETURN VAL(CARDINAL, x);
END maxCols;

PROCEDURE SetCursor ( row, col : CARDINAL; VAR status : Status );
BEGIN
  IF NOT initialised THEN
    status := NotInitialised;
    RETURN;
  END;

  IF (row >= maxRows()) OR (col >= maxCols()) THEN
    status := OutOfBounds;
    RETURN;
  END;

  CheckRes(curses0.wmove(stdscr, VAL(INTEGER32, row), VAL(INTEGER32, col)), status);
END SetCursor;

PROCEDURE row () : CARDINAL;
VAR
  y : INTEGER32;
BEGIN
  IF NOT initialised THEN
    RETURN 0;
  END;
  y := curses0.getcury(stdscr);
  IF y < 0 THEN
    RETURN 0;
  END;
  RETURN VAL(CARDINAL, y);
END row;

PROCEDURE col () : CARDINAL;
VAR
  x : INTEGER32;
BEGIN
  IF NOT initialised THEN
    RETURN 0;
  END;
  x := curses0.getcurx(stdscr);
  IF x < 0 THEN
    RETURN 0;
  END;
  RETURN VAL(CARDINAL, x);
END col;

(* ---------------------------------------------------------------------------
 * Buffered I/O
 * ------------------------------------------------------------------------ *)

PROCEDURE PutChar ( ch : CHAR; VAR status : Status );
BEGIN
  IF NOT initialised THEN
    status := NotInitialised;
    RETURN;
  END;

  CheckRes(curses0.waddch(stdscr, VAL(CARDINAL32, ORD(ch))), status);
END PutChar;

PROCEDURE GetChar ( VAR ch : CHAR; VAR status : Status );
VAR
  c : INTEGER32;
BEGIN
  ch := 0C;

  IF NOT initialised THEN
    status := NotInitialised;
    RETURN;
  END;

  c := curses0.wgetch(stdscr);
  IF c = ERR THEN
    status := NoInput;
  ELSIF (c >= 0) AND (c <= 255) THEN
    ch     := CHR(VAL(CARDINAL, c));
    status := Success;
  ELSE
    status := Failure;
  END;
END GetChar;

PROCEDURE PutString ( str : ARRAY OF CHAR; VAR status : Status );
VAR
  len : CARDINAL;
BEGIN
  IF NOT initialised THEN
    status := NotInitialised;
    RETURN;
  END;

  (* Find NUL terminator if present, otherwise use full open array length *)
  len := 0;
  WHILE (len <= HIGH(str)) AND (str[len] # 0C) DO
    INC(len);
  END;

  IF len = 0 THEN
    status := Success;
    RETURN;
  END;

  CheckRes(curses0.waddnstr(stdscr, ADR(str), VAL(INTEGER32, len)), status);
END PutString;

PROCEDURE GetString ( VAR str : ARRAY OF CHAR; VAR status : Status );
BEGIN
  IF NOT initialised THEN
    status := NotInitialised;
    RETURN;
  END;

  (* Leave room for trailing NUL byte written by wgetnstr *)
  CheckRes(curses0.wgetnstr(stdscr, ADR(str), VAL(INTEGER32, HIGH(str))), status);
END GetString;

PROCEDURE Refresh ( VAR status : Status );
BEGIN
  IF NOT initialised THEN
    status := NotInitialised;
    RETURN;
  END;

  CheckRes(curses0.wrefresh(stdscr), status);
END Refresh;

(* ---------------------------------------------------------------------------
 * Unbuffered I/O
 * ------------------------------------------------------------------------ *)

PROCEDURE WriteChar ( ch : CHAR; VAR status : Status );
BEGIN
  PutChar(ch, status);
  IF status = Success THEN
    Refresh(status);
  END;
END WriteChar;

PROCEDURE WriteString ( str : ARRAY OF CHAR; VAR status : Status );
BEGIN
  PutString(str, status);
  IF status = Success THEN
    Refresh(status);
  END;
END WriteString;

(* ---------------------------------------------------------------------------
 * Clearance
 * ------------------------------------------------------------------------ *)

PROCEDURE Erase ( VAR status : Status );
BEGIN
  IF NOT initialised THEN
    status := NotInitialised;
    RETURN;
  END;

  CheckRes(curses0.werase(stdscr), status);
END Erase;

PROCEDURE Clear ( VAR status : Status );
BEGIN
  IF NOT initialised THEN
    status := NotInitialised;
    RETURN;
  END;

  CheckRes(curses0.wclear(stdscr), status);
END Clear;

PROCEDURE ClearToEOL ( VAR status : Status );
BEGIN
  IF NOT initialised THEN
    status := NotInitialised;
    RETURN;
  END;

  CheckRes(curses0.wclrtoeol(stdscr), status);
END ClearToEOL;

PROCEDURE ClearToBottom ( VAR status : Status );
BEGIN
  IF NOT initialised THEN
    status := NotInitialised;
    RETURN;
  END;

  CheckRes(curses0.wclrtobot(stdscr), status);
END ClearToBottom;

(* ---------------------------------------------------------------------------
 * End Session
 * ------------------------------------------------------------------------ *)

PROCEDURE End ( VAR status : Status );
BEGIN
  IF NOT initialised THEN
    status := NotInitialised;
    RETURN;
  END;

  CheckRes(curses0.endwin(), status);
  IF status = Success THEN
    initialised := FALSE;
    stdscr      := NIL;
    curAttr     := A_NORMAL;
  END;
END End;

BEGIN
  stdscr      := NIL;
  initialised := FALSE;
  curMode     := Cooked;
  curAttr     := A_NORMAL;
END Curses.
