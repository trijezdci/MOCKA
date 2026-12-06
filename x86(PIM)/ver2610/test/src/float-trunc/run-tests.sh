#/!bin/sh

# Test of deprecation message for FLOAT and TRUNC

/mnt/mocka32/ver2610/bin/mocka2610 \
  -elf \
  -asm /mnt/mocka32/ver2610/devtools/asm \
  -link /mnt/mocka32/ver2610/devtools/link \
  -syslib /mnt/mocka32/ver2610/lib \
  -d /mnt/mocka32/ver2610/lib \
  -d /mnt/mocka32/ver2610/lib64 \
  -c FloatTruncTest

rm -f /tmp/FloatTruncTest.*
# EOF
