#!/bin/sh
# Build a native macOS .pkg installer for MOCKA (x86_64 / amd64)
set -e

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
REPO_ROOT="${REPO_ROOT:-$(cd "$SCRIPT_DIR/../.." && pwd)}"
SRC_ROOT="$REPO_ROOT/amd64(PIM)/ver2612"
MACH_RTS="${MACH_RTS:-$HOME/Documents/MOCKA32/ver2612/mach64/m2rts}"
STAGE_DIR="${1:-/tmp/mocka-macos-stage}"
OUT_DIR="${2:-$HOME/tmp}"
LIB_BUILD="/tmp/mocka-macos-libbuild"

rm -rf "$STAGE_DIR" "$LIB_BUILD"
mkdir -p "$STAGE_DIR/usr/local/bin" \
         "$STAGE_DIR/usr/local/libexec/mocka" \
         "$STAGE_DIR/usr/local/lib/mocka" \
         "$STAGE_DIR/usr/local/share/man/man1" \
         "$OUT_DIR" \
         "$LIB_BUILD"

# 1. User-facing /usr/local/bin/mocka wrapper (-mach for macOS Mach-O)
cat << 'WRAP' > "$STAGE_DIR/usr/local/bin/mocka"
#!/bin/sh
exec /usr/local/libexec/mocka/mocka \
  -mach \
  -nowarn \
  -asm /usr/local/libexec/mocka/asm \
  -link /usr/local/libexec/mocka/link \
  -syslib /usr/local/lib/mocka \
  -d . \
  -d /usr/local/lib/mocka \
  "$@"
WRAP
chmod 755 "$STAGE_DIR/usr/local/bin/mocka"

# 2. Compiler binary (stripped) and helper scripts in /usr/local/libexec/mocka
install -m 755 -s "$SRC_ROOT/bin/mocka2612-mach-amd64" "$STAGE_DIR/usr/local/libexec/mocka/mocka"
install -m 755 "$SRC_ROOT/devtools/asm" "$STAGE_DIR/usr/local/libexec/mocka/asm"
sed -e 's|SCRIPT_DIR=.*|RTS_DIR="/usr/local/lib/mocka"; LIB_DIR="/usr/local/lib/mocka"|' \
    -e 's|RTS_DIR="$SCRIPT_DIR/../m2rts"||' \
    -e 's|LIB_DIR="$SCRIPT_DIR/../lib"||' \
    "$SRC_ROOT/devtools/link" > "$STAGE_DIR/usr/local/libexec/mocka/link"
chmod 755 "$STAGE_DIR/usr/local/libexec/mocka/link"

# 3. Build Mach-O runtime & standard libraries (without -S so .dep files are generated)
cp -Rp "$SRC_ROOT/bin" "$SRC_ROOT/devtools" "$SRC_ROOT/m2rts" "$SRC_ROOT/lib" "$SRC_ROOT/lib64" "$LIB_BUILD/"
if [ -d "$MACH_RTS" ]; then
  cp -p "$MACH_RTS/"*.s "$LIB_BUILD/m2rts/"
fi
sed -i '' 's|-S -c|-c|g' "$LIB_BUILD/lib/make-mocka-lib.sh" "$LIB_BUILD/lib64/make-64bit-numlibs.sh"
(cd "$LIB_BUILD/m2rts" && sh ./make-m2rts.sh)
(cd "$LIB_BUILD/lib" && sh ./make-mocka-lib.sh)
(cd "$LIB_BUILD/lib64" && sh ./make-64bit-numlibs.sh)

install -m 644 "$LIB_BUILD/m2rts/"*.def "$LIB_BUILD/m2rts/"*.sym "$LIB_BUILD/m2rts/"*.dep "$LIB_BUILD/m2rts/"*.o "$STAGE_DIR/usr/local/lib/mocka/"
install -m 644 "$LIB_BUILD/lib/"*.def "$LIB_BUILD/lib/"*.sym "$LIB_BUILD/lib/"*.dep "$LIB_BUILD/lib/"*.o "$STAGE_DIR/usr/local/lib/mocka/"
install -m 644 "$LIB_BUILD/lib64/"*.def "$LIB_BUILD/lib64/"*.sym "$LIB_BUILD/lib64/"*.dep "$LIB_BUILD/lib64/"*.o "$STAGE_DIR/usr/local/lib/mocka/"

# 4. Man page
install -m 644 "$SRC_ROOT/man/mocka.1" "$STAGE_DIR/usr/local/share/man/man1/mocka.1"

find "$STAGE_DIR" -name "._*" -delete
export COPYFILE_DISABLE=1

# 5. Build native macOS .pkg installer
pkgbuild \
  --root "$STAGE_DIR" \
  --identifier "org.modula2.mocka" \
  --version "2612" \
  --install-location "/" \
  "$OUT_DIR/mocka-2612-macos-amd64.pkg"

rm -rf "$LIB_BUILD"
ls -lh "$OUT_DIR/mocka-2612-macos-amd64.pkg"
