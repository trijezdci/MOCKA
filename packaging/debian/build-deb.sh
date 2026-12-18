#!/bin/sh
# Build a native Debian/Ubuntu .deb package for MOCKA (amd64)
set -e

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
SRC_ROOT="${SRC_ROOT:-$(cd "$SCRIPT_DIR/../../amd64(PIM)/ver2612" && pwd)}"
STAGE_DIR="${1:-/tmp/mocka-deb-stage}"
OUT_DIR="${2:-/tmp/mocka-deb-pkg}"
LIB_BUILD="/tmp/mocka-deb-libbuild"

BIN_SRC="$SRC_ROOT/bin/mocka2612-linux-amd64"
[ -x "$BIN_SRC" ] || BIN_SRC="$SRC_ROOT/bin/mocka2612-amd64"

rm -rf "$STAGE_DIR" "$OUT_DIR" "$LIB_BUILD"
mkdir -p "$STAGE_DIR/DEBIAN" \
         "$STAGE_DIR/usr/bin" \
         "$STAGE_DIR/usr/libexec/mocka" \
         "$STAGE_DIR/usr/lib/mocka" \
         "$STAGE_DIR/usr/share/man/man1" \
         "$STAGE_DIR/usr/share/doc/mocka" \
         "$OUT_DIR" \
         "$LIB_BUILD"

# 1. User-facing /usr/bin/mocka wrapper
cat << 'WRAP' > "$STAGE_DIR/usr/bin/mocka"
#!/bin/sh
exec /usr/libexec/mocka/mocka \
  -elf \
  -nowarn \
  -asm /usr/libexec/mocka/asm \
  -link /usr/libexec/mocka/link \
  -syslib /usr/lib/mocka \
  -d . \
  -d /usr/lib/mocka \
  "$@"
WRAP
chmod 755 "$STAGE_DIR/usr/bin/mocka"

# 2. Compiler binary (stripped) and helper scripts in /usr/libexec/mocka
install -m 755 -s "$BIN_SRC" "$STAGE_DIR/usr/libexec/mocka/mocka"
install -m 755 "$SRC_ROOT/devtools/asm" "$STAGE_DIR/usr/libexec/mocka/asm"
sed -e 's|SCRIPT_DIR=.*|RTS_DIR="/usr/lib/mocka"; LIB_DIR="/usr/lib/mocka"|' \
    -e 's|RTS_DIR="$SCRIPT_DIR/../m2rts"||' \
    -e 's|LIB_DIR="$SCRIPT_DIR/../lib"||' \
    "$SRC_ROOT/devtools/link" > "$STAGE_DIR/usr/libexec/mocka/link"
chmod 755 "$STAGE_DIR/usr/libexec/mocka/link"

# 3. Build runtime & standard libraries (without -S so .dep reference files are generated)
cp -Rp "$SRC_ROOT/bin" "$SRC_ROOT/devtools" "$SRC_ROOT/m2rts" "$SRC_ROOT/lib" "$SRC_ROOT/lib64" "$LIB_BUILD/"
sed -i 's|-S -c|-c|g' "$LIB_BUILD/lib/make-mocka-lib.sh" "$LIB_BUILD/lib64/make-64bit-numlibs.sh"
(cd "$LIB_BUILD/m2rts" && sh ./make-m2rts.sh)
(cd "$LIB_BUILD/lib" && sh ./make-mocka-lib.sh)
(cd "$LIB_BUILD/lib64" && sh ./make-64bit-numlibs.sh)

install -m 644 "$LIB_BUILD/m2rts/"*.def "$LIB_BUILD/m2rts/"*.sym "$LIB_BUILD/m2rts/"*.dep "$LIB_BUILD/m2rts/"*.o "$STAGE_DIR/usr/lib/mocka/"
install -m 644 "$LIB_BUILD/lib/"*.def "$LIB_BUILD/lib/"*.sym "$LIB_BUILD/lib/"*.dep "$LIB_BUILD/lib/"*.o "$STAGE_DIR/usr/lib/mocka/"
install -m 644 "$LIB_BUILD/lib64/"*.def "$LIB_BUILD/lib64/"*.sym "$LIB_BUILD/lib64/"*.dep "$LIB_BUILD/lib64/"*.o "$STAGE_DIR/usr/lib/mocka/"

# 4. Compressed man page and copyright file
MAN_SRC=$(find "$SRC_ROOT/.." -maxdepth 3 -name "mocka.1" 2>/dev/null | head -n 1); if [ -n "$MAN_SRC" ]; then gzip -9cn "$MAN_SRC" > "$STAGE_DIR/usr/share/man/man1/mocka.1.gz" && chmod 644 "$STAGE_DIR/usr/share/man/man1/mocka.1.gz"; else rmdir "$STAGE_DIR/usr/share/man/man1" 2>/dev/null || true; fi

REPO_URL="https://github.com""/trijezdci/MOCKA"
cat << COPY > "$STAGE_DIR/usr/share/doc/mocka/copyright"
Format: https://debian.org
Upstream-Name: mocka
Source: $REPO_URL

Files: *
Copyright: GMD Karlsruhe / Benjamin Kowarsch
License: BSD-3-Clause
COPY
chmod 644 "$STAGE_DIR/usr/share/doc/mocka/copyright"

# 5. DEBIAN/control metadata
INSTALLED_SIZE=$(du -sk "$STAGE_DIR/usr" | awk '{print $1}')
cat << CTRL > "$STAGE_DIR/DEBIAN/control"
Package: mocka
Version: 2612
Section: devel
Priority: optional
Architecture: amd64
Installed-Size: $INSTALLED_SIZE
Depends: gcc | clang, binutils, libc6-dev
Maintainer: Benjamin Kowarsch <trijezdci@gmail.com>
Homepage: $REPO_URL
Description: MOCKA Modula-2 compiler
 MOCKA is a fast, reliable Modula-2 compiler originally developed at
 the German National Research Centre for Mathematics and Data Processing (GMD),
 following the 3rd edition of Wirth's Programming in Modula-2 monograph with some
 extensions.
 .
 This package provides the native Linux amd64 edition with basic DWARF v4 debug
 support.
CTRL
chmod 644 "$STAGE_DIR/DEBIAN/control"

# 6. Build .deb archive
dpkg-deb --build --root-owner-group "$STAGE_DIR" "$OUT_DIR/mocka_2612_amd64.deb"
rm -rf "$LIB_BUILD"
ls -lh "$OUT_DIR/mocka_2612_amd64.deb"
