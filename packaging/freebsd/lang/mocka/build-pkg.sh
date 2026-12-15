#!/bin/sh
# Build a native FreeBSD .pkg archive for MOCKA without requiring /usr/ports
set -e

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
REPO_ROOT="${REPO_ROOT:-$HOME/repos/MOCKA}"
SRC_ROOT="$REPO_ROOT/amd64(PIM)/ver2612"
STAGE_DIR="${1:-/tmp/mocka-stage}"
OUT_DIR="${2:-/tmp/mocka-port-pkg}"
LIB_BUILD="/tmp/mocka-pkg-libbuild"
PREFIX="/usr/local"

rm -rf "$STAGE_DIR" "$OUT_DIR" "$LIB_BUILD"
mkdir -p "$STAGE_DIR$PREFIX/bin" \
         "$STAGE_DIR$PREFIX/libexec/mocka" \
         "$STAGE_DIR$PREFIX/lib/mocka" \
         "$STAGE_DIR$PREFIX/share/man/man1" \
         "$OUT_DIR" \
         "$LIB_BUILD"

# 1. User-facing /usr/local/bin/mocka wrapper
cat << 'WRAP' > "$STAGE_DIR$PREFIX/bin/mocka"
#!/bin/sh
exec /usr/local/libexec/mocka/mocka \
  -elf \
  -nowarn \
  -asm /usr/local/libexec/mocka/asm \
  -link /usr/local/libexec/mocka/link \
  -syslib /usr/local/lib/mocka \
  -d . \
  -d /usr/local/lib/mocka \
  "$@"
WRAP
chmod 755 "$STAGE_DIR$PREFIX/bin/mocka"

# 2. Compiler binary (stripped) and helper scripts in /usr/local/libexec/mocka
install -m 755 -s "$SRC_ROOT/bin/mocka2612-bsd-amd64" "$STAGE_DIR$PREFIX/libexec/mocka/mocka"
install -m 755 "$SRC_ROOT/devtools/asm" "$STAGE_DIR$PREFIX/libexec/mocka/asm"
sed -e 's|SCRIPT_DIR=.*|RTS_DIR="/usr/local/lib/mocka"; LIB_DIR="/usr/local/lib/mocka"|' \
    -e 's|RTS_DIR="$SCRIPT_DIR/../m2rts"||' \
    -e 's|LIB_DIR="$SCRIPT_DIR/../lib"||' \
    -e 's|-no-pie||' \
    "$SRC_ROOT/devtools/link" > "$STAGE_DIR$PREFIX/libexec/mocka/link"
chmod 755 "$STAGE_DIR$PREFIX/libexec/mocka/link"

# 3. Build runtime & standard libraries (without -S so .rf reference files are generated)
cp -Rp "$SRC_ROOT/bin" "$SRC_ROOT/devtools" "$SRC_ROOT/m2rts" "$SRC_ROOT/lib" "$SRC_ROOT/lib64" "$LIB_BUILD/"
sed -i '' 's|-S -c|-c|g' "$LIB_BUILD/lib/make-mocka-lib.sh" "$LIB_BUILD/lib64/make-64bit-numlibs.sh"
(cd "$LIB_BUILD/m2rts" && sh ./make-m2rts.sh)
(cd "$LIB_BUILD/lib" && sh ./make-mocka-lib.sh)
(cd "$LIB_BUILD/lib64" && sh ./make-64bit-numlibs.sh)

install -m 644 "$LIB_BUILD/m2rts/"*.def "$LIB_BUILD/m2rts/"*.sym "$LIB_BUILD/m2rts/"*.dep "$LIB_BUILD/m2rts/"*.o "$STAGE_DIR$PREFIX/lib/mocka/"
install -m 644 "$LIB_BUILD/lib/"*.def "$LIB_BUILD/lib/"*.sym "$LIB_BUILD/lib/"*.dep "$LIB_BUILD/lib/"*.o "$STAGE_DIR$PREFIX/lib/mocka/"
install -m 644 "$LIB_BUILD/lib64/"*.def "$LIB_BUILD/lib64/"*.sym "$LIB_BUILD/lib64/"*.dep "$LIB_BUILD/lib64/"*.o "$STAGE_DIR$PREFIX/lib/mocka/"

# 4. Compressed man page
gzip -cn "$SRC_ROOT/man/mocka.1" > "$STAGE_DIR$PREFIX/share/man/man1/mocka.1.gz"
chmod 644 "$STAGE_DIR$PREFIX/share/man/man1/mocka.1.gz"

# 5. Generate pkg-plist and +MANIFEST
(cd "$STAGE_DIR$PREFIX" && find . -type f | sed 's|^\./||' | sort) > "$SCRIPT_DIR/pkg-plist"

FLATSIZE=$(find "$STAGE_DIR$PREFIX" -type f -exec stat -f %z {} + | awk '{s+=$1} END {print s}')
ABI=$(pkg config ABI)

cat << MANIFEST > "$STAGE_DIR/+MANIFEST"
name: mocka
version: "2612"
origin: lang/mocka
comment: "MOCKA Modula-2 compiler"
www: "https://github.com"
maintainer: "benjamin@local"
prefix: "/usr/local"
abi: "$ABI"
arch: "$ABI"
licenselogic: single
licenses: [BSD3CLAUSE]
flatsize: $FLATSIZE
desc: <<EOD
MOCKA is a fast, high-quality Modula-2 compiler originally developed at
GMD (Gesellschaft fuer Mathematik und Datenverarbeitung) in Karlsruhe,
implementing Wirth's Programming in Modula-2 (3rd edition / PIM3).

This port provides the native FreeBSD edition with DWARF v4 debug
line/symbol support and 64-bit numeric libraries.
EOD
MANIFEST

pkg create -m "$STAGE_DIR" -r "$STAGE_DIR" -p "$SCRIPT_DIR/pkg-plist" -o "$OUT_DIR"
rm -rf "$LIB_BUILD"
ls -lh "$OUT_DIR"
