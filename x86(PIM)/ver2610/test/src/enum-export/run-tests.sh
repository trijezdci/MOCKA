cat > Bar.def << 'EOF'
DEFINITION MODULE Bar;
TYPE Status = ( Success, Failure );
END Bar.
EOF
cat > Foo.def << 'EOF'
DEFINITION MODULE Foo;
IMPORT Bar;
TYPE Status = Bar.Status;
END Foo.
EOF
cat > TestEnumExpQual.mod << 'EOF'
MODULE TestEnumExpQual;
IMPORT Foo;
VAR s : Foo.Status;
BEGIN
  s := Foo.Success;
END TestEnumExpQual.
EOF
cat > TestEnumExpUnqual.mod << 'EOF'
MODULE TestEnumExpUnqual;
FROM Foo IMPORT Status;
VAR s : Status;
BEGIN
  s := Failure;
END TestEnumExpUnqual.
EOF
/mnt/mocka32/ver2610/devtools/mocka32 -d /mnt/mocka32/ver2610/lib -s Bar && \
/mnt/mocka32/ver2610/devtools/mocka32 -d /mnt/mocka32/ver2610/lib -s Foo && \
/mnt/mocka32/ver2610/devtools/mocka32 -d /mnt/mocka32/ver2610/lib -c TestEnumExpQual && \
/mnt/mocka32/ver2610/devtools/mocka32 -d /mnt/mocka32/ver2610/lib -c TestEnumExpUnqual && \
echo "*** ENUM EXPORT TEST PASSED ***"


