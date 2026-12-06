	.comm ByteIO_s, 716
	.text
	.stabs "/mnt/mocka32/ver2610/lib/",100,0,0,.LBB0
	.stabs "ByteIO.mod",100,0,0,.LBB0
.LBB0:
	.stabs "BOOLEAN:t1=eTRUE:1,FALSE:0,;",0x80,0,0,0
	.stabs "CHAR:t2=r2;0;255;",0x80,0,0,0
	.stabs "SHORTCARD:t3=r3;0;65535;",0x80,0,0,0
	.stabs "LONGCARD:t4=r4;0;-1;",0x80,0,0,0
	.stabs "CARDINAL:t5=r5;0;-1;",0x80,0,0,0
	.stabs "SHORTINT:t6=r6;-32768;32767;",0x80,0,0,0
	.stabs "LONGINT:t7=r7;-2147483648;2147483647;",0x80,0,0,0
	.stabs "INTEGER:t8=r8;-2147483648;2147483647;",0x80,0,0,0
	.stabs "REAL:t9=r8;4;0;",0x80,0,0,0
	.stabs "LONGREAL:t10=r8;8;0;",0x80,0,0,0
	.stabs "BITSET:t11=r4;0;-1",0x80,0,0,0
	.stabs "WORD:t13=r13;0;255;",0x80,0,0,0
	.stabs "BYTE:t14=r2;0;255",0x80,0,0,0
	.stabs "VOID:t16=16",0x80,0,0,0
	.stabs "ADDRESS:t15=*16",0x80,0,0,0
	.stabs "PROC:t12=*f16;",0x80,0,0,0
	.stabs "CARDINAL64:t17=r17;0;01777777777777777777777;",0x80,0,0,0
	.stabs "INTEGER64:t18=r18;01000000000000000000000;0777777777777777777777;",0x80,0,0,0
	.globl	Storage_DEALLOCATE
	.globl	Storage_ALLOCATE
	.globl	BasicIO_Accessible
	.globl	BasicIO_Write
	.globl	BasicIO_Read
	.globl	BasicIO_Erase
	.globl	BasicIO_Close
	.globl	BasicIO_OpenOutput
	.globl	BasicIO_OpenInput
	.globl	abort
	.globl	exit
	.globl	system
	.globl	times
	.globl	time
	.globl	fstat
	.globl	stat
	.globl	free
	.globl	malloc
	.globl	sbrk
	.globl	write
	.globl	read
	.globl	unlink
	.globl	close
	.globl	open
	.globl	creat
	.globl	access
	.globl	umask
	.globl	ByteIO
	.globl	ByteIO_FillBuffer
	.globl	ByteIO_EmitBuffer
	.globl	ByteIO_Erase
	.globl	ByteIO_Accessible
	.globl	ByteIO_EOF
	.globl	ByteIO_Done
	.globl	ByteIO_PutBf
	.globl	ByteIO_PutItem
	.globl	ByteIO_PutBytes
	.globl	ByteIO_PutByte
	.globl	ByteIO_GetItem
	.globl	ByteIO_GetBytes
	.globl	ByteIO_UndoGetByte
	.globl	ByteIO_GetByte
	.globl	ByteIO_Close
	.globl	ByteIO_OpenOutput
	.globl	ByteIO_OpenInput
	.stabs "ByteIO_FillBuffer:F16",36,0,0,ByteIO_FillBuffer
	.align 4
ByteIO_FillBuffer:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab1, %esp
.LN1:
	.stabn  68,0,222,.LN1-ByteIO_FillBuffer		# line 222, column 3
.LBB1:
.LN2:
	.stabn  68,0,223,.LN2-ByteIO_FillBuffer		# line 223, column 6
	leal	-8(%ebp),%eax
	pushl	%eax
	pushl	$1024
	movl	8(%ebp),%eax
	pushl	ByteIO_s + 104(,%eax,4)
	pushl	8(%ebp)
	call	BasicIO_Read
	addl	$16, %esp
.LN3:
	.stabn  68,0,224,.LN3-ByteIO_FillBuffer		# line 224, column 6
	cmpl	$0,-8(%ebp)
	jle	.Lab4
.Lab3:
.LN4:
	.stabn  68,0,225,.LN4-ByteIO_FillBuffer		# line 225, column 20
	movl	8(%ebp),%ebx
	movl	8(%ebp),%eax
	movl	ByteIO_s + 104(,%eax,4),%eax
	movl	%eax,ByteIO_s + 308(,%ebx,4) 
.LN5:
	.stabn  68,0,226,.LN5-ByteIO_FillBuffer		# line 226, column 21
	movl	8(%ebp),%ecx
	movl	8(%ebp),%ebx
	movl	-8(%ebp),%eax
 	addl	ByteIO_s + 104(,%ebx,4),%eax 
 	subl	$1,%eax 
	movl	%eax,ByteIO_s + 512(,%ecx,4) 
.LN6:
	.stabn  68,0,227,.LN6-ByteIO_FillBuffer		# line 227, column 22
	movb	$1,BasicIO_s 
.LN7:
	.stabn  68,0,228,.LN7-ByteIO_FillBuffer		# line 228, column 25
	movl	8(%ebp),%eax
	movb	$0,ByteIO_s(%eax) 
	jmp	.Lab2
.Lab4:
.LN8:
	.stabn  68,0,230,.LN8-ByteIO_FillBuffer		# line 230, column 20
	movl	8(%ebp),%ebx
	movl	8(%ebp),%eax
	movl	ByteIO_s + 104(,%eax,4),%eax
	movl	%eax,ByteIO_s + 308(,%ebx,4) 
.LN9:
	.stabn  68,0,231,.LN9-ByteIO_FillBuffer		# line 231, column 21
	movl	8(%ebp),%ebx
	movl	8(%ebp),%eax
	movl	ByteIO_s + 104(,%eax,4),%eax
 	subl	$1,%eax 
	movl	%eax,ByteIO_s + 512(,%ebx,4) 
.LN10:
	.stabn  68,0,232,.LN10-ByteIO_FillBuffer		# line 232, column 22
	movb	$0,BasicIO_s 
.LN11:
	.stabn  68,0,233,.LN11-ByteIO_FillBuffer		# line 233, column 25
	movl	8(%ebp),%ebx
	cmpl	$0,-8(%ebp)
	sete	%al
	movb	%al,ByteIO_s(%ebx) 
.Lab2:
.LN12:
	.stabn  68,0,234,.LN12-ByteIO_FillBuffer		# line 234, column 0
.LBE1:
	leave
	ret
	.Lab1 = 8
	.stabs "n:7",128,0,4,-8
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB1-ByteIO_FillBuffer
	.stabn 224,0,0,.LBE1-ByteIO_FillBuffer
	.stabs "ByteIO_EmitBuffer:F16",36,0,0,ByteIO_EmitBuffer
	.align 4
ByteIO_EmitBuffer:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab5, %esp
.LN13:
	.stabn  68,0,214,.LN13-ByteIO_EmitBuffer		# line 214, column 3
.LBB2:
.LN14:
	.stabn  68,0,215,.LN14-ByteIO_EmitBuffer		# line 215, column 6
	movl	8(%ebp),%eax
	movl	ByteIO_s + 308(,%eax,4),%ebx
	movl	8(%ebp),%eax
 	subl	ByteIO_s + 104(,%eax,4),%ebx 
	pushl	%ebx
	movl	8(%ebp),%eax
	pushl	ByteIO_s + 104(,%eax,4)
	pushl	8(%ebp)
	call	BasicIO_Write
	addl	$12, %esp
.LN15:
	.stabn  68,0,216,.LN15-ByteIO_EmitBuffer		# line 216, column 17
	movl	8(%ebp),%ebx
	movl	8(%ebp),%eax
	movl	ByteIO_s + 104(,%eax,4),%eax
	movl	%eax,ByteIO_s + 308(,%ebx,4) 
.LN16:
	.stabn  68,0,217,.LN16-ByteIO_EmitBuffer		# line 217, column 19
	movb	$1,BasicIO_s 
.LN17:
	.stabn  68,0,218,.LN17-ByteIO_EmitBuffer		# line 218, column 0
.LBE2:
	leave
	ret
	.Lab5 = 4
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB2-ByteIO_EmitBuffer
	.stabn 224,0,0,.LBE2-ByteIO_EmitBuffer
	.stabs "ByteIO_Erase:F16",36,0,0,ByteIO_Erase
	.align 4
ByteIO_Erase:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab6, %esp
.LN18:
	.stabn  68,0,207,.LN18-ByteIO_Erase		# line 207, column 3
.LBB3:
.LN19:
	.stabn  68,0,208,.LN19-ByteIO_Erase		# line 208, column 5
	pushl	16(%ebp)
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	BasicIO_Erase
	addl	$12, %esp
.LN20:
	.stabn  68,0,209,.LN20-ByteIO_Erase		# line 209, column 0
.LBE3:
	leave
	ret
	.Lab6 = 4
	.stabs "ok:v1",160,0,1,16
	.stabs "name:p19=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB3-ByteIO_Erase
	.stabn 224,0,0,.LBE3-ByteIO_Erase
	.stabs "ByteIO_Accessible:F1",36,0,0,ByteIO_Accessible
	.align 4
ByteIO_Accessible:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab7, %esp
.LN21:
	.stabn  68,0,202,.LN21-ByteIO_Accessible		# line 202, column 3
.LBB4:
.LN22:
	.stabn  68,0,203,.LN22-ByteIO_Accessible		# line 203, column 5
	movzbl	16(%ebp),%eax
	pushl	%eax
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	BasicIO_Accessible
	addl	$12, %esp
	leave
	ret
.LN23:
	.stabn  68,0,204,.LN23-ByteIO_Accessible		# line 204, column 0
	call	ReturnErr_
.LBE4:
	leave
	ret
	.Lab7 = 4
	.stabs "ForWriting:p1",160,0,1,16
	.stabs "name:p20=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB4-ByteIO_Accessible
	.stabn 224,0,0,.LBE4-ByteIO_Accessible
	.stabs "ByteIO_EOF:F1",36,0,0,ByteIO_EOF
	.align 4
ByteIO_EOF:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab8, %esp
.LN24:
	.stabn  68,0,191,.LN24-ByteIO_EOF		# line 191, column 3
.LBB5:
.LN25:
	.stabn  68,0,192,.LN25-ByteIO_EOF		# line 192, column 6
	movl	8(%ebp),%eax
	cmpb	$0,ByteIO_s + 51(%eax)
	je	.Lab9
.Lab10:
.LN26:
	.stabn  68,0,192,.LN26-ByteIO_EOF		# line 192, column 29
	movb	$1,%al
	leave
	ret
.Lab9:
.LN27:
	.stabn  68,0,193,.LN27-ByteIO_EOF		# line 193, column 6
	movl	8(%ebp),%eax
	movl	ByteIO_s + 308(,%eax,4),%ebx
	movl	8(%ebp),%eax
	cmpl	ByteIO_s + 512(,%eax,4),%ebx
	jle	.Lab11
.Lab12:
.LN28:
	.stabn  68,0,194,.LN28-ByteIO_EOF		# line 194, column 9
	pushl	8(%ebp)
	call	ByteIO_FillBuffer
	addl	$4, %esp
.LN29:
	.stabn  68,0,195,.LN29-ByteIO_EOF		# line 195, column 9
	movl	8(%ebp),%eax
	movb	ByteIO_s(%eax),%al
	leave
	ret
.Lab11:
.LN30:
	.stabn  68,0,197,.LN30-ByteIO_EOF		# line 197, column 6
	movb	$0,%al
	leave
	ret
.LN31:
	.stabn  68,0,198,.LN31-ByteIO_EOF		# line 198, column 0
	call	ReturnErr_
.LBE5:
	leave
	ret
	.Lab8 = 4
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB5-ByteIO_EOF
	.stabn 224,0,0,.LBE5-ByteIO_EOF
	.stabs "ByteIO_Done:F1",36,0,0,ByteIO_Done
	.align 4
ByteIO_Done:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab13, %esp
.LN32:
	.stabn  68,0,186,.LN32-ByteIO_Done		# line 186, column 3
.LBB6:
.LN33:
	.stabn  68,0,187,.LN33-ByteIO_Done		# line 187, column 6
	movb	BasicIO_s,%al
	leave
	ret
.LN34:
	.stabn  68,0,188,.LN34-ByteIO_Done		# line 188, column 0
	call	ReturnErr_
.LBE6:
	leave
	ret
	.Lab13 = 4
	.stabn 192,0,0,.LBB6-ByteIO_Done
	.stabn 224,0,0,.LBE6-ByteIO_Done
	.stabs "ByteIO_PutBf:F16",36,0,0,ByteIO_PutBf
	.align 4
ByteIO_PutBf:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab14, %esp
.LN35:
	.stabn  68,0,181,.LN35-ByteIO_PutBf		# line 181, column 3
.LBB7:
.LN36:
	.stabn  68,0,182,.LN36-ByteIO_PutBf		# line 182, column 6
	movl	8(%ebp),%eax
	movl	ByteIO_s + 308(,%eax,4),%ebx
	movl	8(%ebp),%eax
	cmpl	ByteIO_s + 104(,%eax,4),%ebx
	je	.Lab15
.Lab16:
.LN37:
	.stabn  68,0,182,.LN37-ByteIO_PutBf		# line 182, column 40
	pushl	8(%ebp)
	call	ByteIO_EmitBuffer
	addl	$4, %esp
.Lab15:
.LN38:
	.stabn  68,0,183,.LN38-ByteIO_PutBf		# line 183, column 0
.LBE7:
	leave
	ret
	.Lab14 = 4
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB7-ByteIO_PutBf
	.stabn 224,0,0,.LBE7-ByteIO_PutBf
	.stabs "ByteIO_PutItem:F16",36,0,0,ByteIO_PutItem
	.align 4
ByteIO_PutItem:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab17, %esp
.LN39:
	.stabn  68,0,162,.LN39-ByteIO_PutItem		# line 162, column 3
.LBB8:
.LN40:
	.stabn  68,0,163,.LN40-ByteIO_PutItem		# line 163, column 8
	movl	$0,-8(%ebp) 
.LN41:
	.stabn  68,0,164,.LN41-ByteIO_PutItem		# line 164, column 10
	movl	$1,%eax
 	addl	16(%ebp),%eax 
	movl	%eax,-12(%ebp) 
	jmp	.Lab18
.Lab19:
.LN42:
	.stabn  68,0,166,.LN42-ByteIO_PutItem		# line 166, column 9
	movl	8(%ebp),%eax
	movl	ByteIO_s + 308(,%eax,4),%ebx
	movl	8(%ebp),%eax
	cmpl	ByteIO_s + 512(,%eax,4),%ebx
	jle	.Lab21
.Lab22:
.LN43:
	.stabn  68,0,167,.LN43-ByteIO_PutItem		# line 167, column 12
	pushl	8(%ebp)
	call	ByteIO_EmitBuffer
	addl	$4, %esp
.LN44:
	.stabn  68,0,168,.LN44-ByteIO_PutItem		# line 168, column 12
	cmpb	$1,BasicIO_s
	je	.Lab23
.Lab24:
.LN45:
	.stabn  68,0,168,.LN45-ByteIO_PutItem		# line 168, column 37
	leave
	ret
.Lab23:
.Lab21:
.LN46:
	.stabn  68,0,170,.LN46-ByteIO_PutItem		# line 170, column 21
	movl	8(%ebp),%eax
	movl	ByteIO_s + 308(,%eax,4),%ebx
	movl	-8(%ebp),%eax
 	addl	12(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN47:
	.stabn  68,0,171,.LN47-ByteIO_PutItem		# line 171, column 9
	movl	8(%ebp),%eax
	incl	ByteIO_s + 308(,%eax,4) 
.LN48:
	.stabn  68,0,172,.LN48-ByteIO_PutItem		# line 172, column 9
	incl	-8(%ebp) 
.Lab18:
.LN49:
	.stabn  68,0,165,.LN49-ByteIO_PutItem		# line 165, column 14
	movl	-8(%ebp),%eax
	cmpl	-12(%ebp),%eax
	jne	.Lab19
.Lab20:
.LN50:
	.stabn  68,0,174,.LN50-ByteIO_PutItem		# line 174, column 19
	movb	$1,BasicIO_s 
.LN51:
	.stabn  68,0,175,.LN51-ByteIO_PutItem		# line 175, column 0
.LBE8:
	leave
	ret
	.Lab17 = 12
	.stabs "len:4",128,0,4,-12
	.stabs "i:4",128,0,4,-8
	.stabs "x:p21=s8start:*13,0,32;high:5,32,32;;",160,0,8,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB8-ByteIO_PutItem
	.stabn 224,0,0,.LBE8-ByteIO_PutItem
	.stabs "ByteIO_PutBytes:F16",36,0,0,ByteIO_PutBytes
	.align 4
ByteIO_PutBytes:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab25, %esp
.LN52:
	.stabn  68,0,146,.LN52-ByteIO_PutBytes		# line 146, column 3
.LBB9:
.LN53:
	.stabn  68,0,147,.LN53-ByteIO_PutBytes		# line 147, column 8
	movl	$0,-8(%ebp) 
	jmp	.Lab26
.Lab27:
.LN54:
	.stabn  68,0,149,.LN54-ByteIO_PutBytes		# line 149, column 9
	movl	8(%ebp),%eax
	movl	ByteIO_s + 308(,%eax,4),%ebx
	movl	8(%ebp),%eax
	cmpl	ByteIO_s + 512(,%eax,4),%ebx
	jle	.Lab29
.Lab30:
.LN55:
	.stabn  68,0,150,.LN55-ByteIO_PutBytes		# line 150, column 12
	pushl	8(%ebp)
	call	ByteIO_EmitBuffer
	addl	$4, %esp
.LN56:
	.stabn  68,0,151,.LN56-ByteIO_PutBytes		# line 151, column 12
	cmpb	$1,BasicIO_s
	je	.Lab31
.Lab32:
.LN57:
	.stabn  68,0,151,.LN57-ByteIO_PutBytes		# line 151, column 37
	leave
	ret
.Lab31:
.Lab29:
.LN58:
	.stabn  68,0,153,.LN58-ByteIO_PutBytes		# line 153, column 21
	movl	8(%ebp),%eax
	movl	ByteIO_s + 308(,%eax,4),%ebx
	movl	-8(%ebp),%eax
 	addl	12(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN59:
	.stabn  68,0,154,.LN59-ByteIO_PutBytes		# line 154, column 9
	movl	8(%ebp),%eax
	incl	ByteIO_s + 308(,%eax,4) 
.LN60:
	.stabn  68,0,155,.LN60-ByteIO_PutBytes		# line 155, column 9
	incl	-8(%ebp) 
.Lab26:
.LN61:
	.stabn  68,0,148,.LN61-ByteIO_PutBytes		# line 148, column 14
	movl	-8(%ebp),%eax
	cmpl	20(%ebp),%eax
	jne	.Lab27
.Lab28:
.LN62:
	.stabn  68,0,157,.LN62-ByteIO_PutBytes		# line 157, column 19
	movb	$1,BasicIO_s 
.LN63:
	.stabn  68,0,158,.LN63-ByteIO_PutBytes		# line 158, column 0
.LBE9:
	leave
	ret
	.Lab25 = 8
	.stabs "i:4",128,0,4,-8
	.stabs "len:p4",160,0,4,20
	.stabs "x:p22=s8start:*13,0,32;high:5,32,32;;",160,0,8,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB9-ByteIO_PutBytes
	.stabn 224,0,0,.LBE9-ByteIO_PutBytes
	.stabs "ByteIO_PutByte:F16",36,0,0,ByteIO_PutByte
	.align 4
ByteIO_PutByte:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab33, %esp
.LN64:
	.stabn  68,0,134,.LN64-ByteIO_PutByte		# line 134, column 3
.LBB10:
.LN65:
	.stabn  68,0,135,.LN65-ByteIO_PutByte		# line 135, column 6
	movl	8(%ebp),%eax
	movl	ByteIO_s + 308(,%eax,4),%ebx
	movl	8(%ebp),%eax
	cmpl	ByteIO_s + 512(,%eax,4),%ebx
	jle	.Lab34
.Lab35:
.LN66:
	.stabn  68,0,136,.LN66-ByteIO_PutByte		# line 136, column 9
	pushl	8(%ebp)
	call	ByteIO_EmitBuffer
	addl	$4, %esp
.LN67:
	.stabn  68,0,137,.LN67-ByteIO_PutByte		# line 137, column 9
	cmpb	$1,BasicIO_s
	je	.Lab36
.Lab37:
.LN68:
	.stabn  68,0,137,.LN68-ByteIO_PutByte		# line 137, column 34
	leave
	ret
.Lab36:
.Lab34:
.LN69:
	.stabn  68,0,139,.LN69-ByteIO_PutByte		# line 139, column 18
	movl	8(%ebp),%eax
	movl	ByteIO_s + 308(,%eax,4),%ebx
	movb	12(%ebp),%al
	movb	%al,(%ebx) 
.LN70:
	.stabn  68,0,140,.LN70-ByteIO_PutByte		# line 140, column 6
	movl	8(%ebp),%eax
	incl	ByteIO_s + 308(,%eax,4) 
.LN71:
	.stabn  68,0,141,.LN71-ByteIO_PutByte		# line 141, column 19
	movb	$1,BasicIO_s 
.LN72:
	.stabn  68,0,142,.LN72-ByteIO_PutByte		# line 142, column 0
.LBE10:
	leave
	ret
	.Lab33 = 4
	.stabs "x:p13",160,0,1,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB10-ByteIO_PutByte
	.stabn 224,0,0,.LBE10-ByteIO_PutByte
	.stabs "ByteIO_GetItem:F16",36,0,0,ByteIO_GetItem
	.align 4
ByteIO_GetItem:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab38, %esp
.LN73:
	.stabn  68,0,118,.LN73-ByteIO_GetItem		# line 118, column 3
.LBB11:
.LN74:
	.stabn  68,0,119,.LN74-ByteIO_GetItem		# line 119, column 8
	movl	$0,-8(%ebp) 
.LN75:
	.stabn  68,0,120,.LN75-ByteIO_GetItem		# line 120, column 10
	movl	$1,%eax
 	addl	16(%ebp),%eax 
	movl	%eax,-12(%ebp) 
	jmp	.Lab39
.Lab40:
.LN76:
	.stabn  68,0,122,.LN76-ByteIO_GetItem		# line 122, column 9
	movl	8(%ebp),%eax
	movl	ByteIO_s + 308(,%eax,4),%ebx
	movl	8(%ebp),%eax
	cmpl	ByteIO_s + 512(,%eax,4),%ebx
	jle	.Lab42
.Lab43:
.LN77:
	.stabn  68,0,123,.LN77-ByteIO_GetItem		# line 123, column 12
	pushl	8(%ebp)
	call	ByteIO_FillBuffer
	addl	$4, %esp
.LN78:
	.stabn  68,0,124,.LN78-ByteIO_GetItem		# line 124, column 12
	cmpb	$1,BasicIO_s
	je	.Lab44
.Lab45:
.LN79:
	.stabn  68,0,124,.LN79-ByteIO_GetItem		# line 124, column 37
	leave
	ret
.Lab44:
.Lab42:
.LN80:
	.stabn  68,0,126,.LN80-ByteIO_GetItem		# line 126, column 14
	movl	-8(%ebp),%ebx
 	addl	12(%ebp),%ebx 
	movl	8(%ebp),%eax
	movl	ByteIO_s + 308(,%eax,4),%eax
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN81:
	.stabn  68,0,127,.LN81-ByteIO_GetItem		# line 127, column 9
	movl	8(%ebp),%eax
	incl	ByteIO_s + 308(,%eax,4) 
.LN82:
	.stabn  68,0,128,.LN82-ByteIO_GetItem		# line 128, column 9
	incl	-8(%ebp) 
.Lab39:
.LN83:
	.stabn  68,0,121,.LN83-ByteIO_GetItem		# line 121, column 14
	movl	-8(%ebp),%eax
	cmpl	-12(%ebp),%eax
	jne	.Lab40
.Lab41:
.LN84:
	.stabn  68,0,130,.LN84-ByteIO_GetItem		# line 130, column 19
	movb	$1,BasicIO_s 
.LN85:
	.stabn  68,0,131,.LN85-ByteIO_GetItem		# line 131, column 0
.LBE11:
	leave
	ret
	.Lab38 = 16
	.stabs "n:7",128,0,4,-16
	.stabs "len:4",128,0,4,-12
	.stabs "i:4",128,0,4,-8
	.stabs "x:p23=s8start:*13,0,32;high:5,32,32;;",160,0,8,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB11-ByteIO_GetItem
	.stabn 224,0,0,.LBE11-ByteIO_GetItem
	.stabs "ByteIO_GetBytes:F16",36,0,0,ByteIO_GetBytes
	.align 4
ByteIO_GetBytes:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab46, %esp
.LN86:
	.stabn  68,0,102,.LN86-ByteIO_GetBytes		# line 102, column 3
.LBB12:
.LN87:
	.stabn  68,0,103,.LN87-ByteIO_GetBytes		# line 103, column 8
	movl	$0,-8(%ebp) 
	jmp	.Lab47
.Lab48:
.LN88:
	.stabn  68,0,105,.LN88-ByteIO_GetBytes		# line 105, column 9
	movl	8(%ebp),%eax
	movl	ByteIO_s + 308(,%eax,4),%ebx
	movl	8(%ebp),%eax
	cmpl	ByteIO_s + 512(,%eax,4),%ebx
	jle	.Lab50
.Lab51:
.LN89:
	.stabn  68,0,106,.LN89-ByteIO_GetBytes		# line 106, column 12
	pushl	8(%ebp)
	call	ByteIO_FillBuffer
	addl	$4, %esp
.LN90:
	.stabn  68,0,107,.LN90-ByteIO_GetBytes		# line 107, column 12
	cmpb	$1,BasicIO_s
	je	.Lab52
.Lab53:
.LN91:
	.stabn  68,0,107,.LN91-ByteIO_GetBytes		# line 107, column 37
	leave
	ret
.Lab52:
.Lab50:
.LN92:
	.stabn  68,0,109,.LN92-ByteIO_GetBytes		# line 109, column 14
	movl	-8(%ebp),%ebx
 	addl	12(%ebp),%ebx 
	movl	8(%ebp),%eax
	movl	ByteIO_s + 308(,%eax,4),%eax
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN93:
	.stabn  68,0,110,.LN93-ByteIO_GetBytes		# line 110, column 9
	movl	8(%ebp),%eax
	incl	ByteIO_s + 308(,%eax,4) 
.LN94:
	.stabn  68,0,111,.LN94-ByteIO_GetBytes		# line 111, column 9
	incl	-8(%ebp) 
.Lab47:
.LN95:
	.stabn  68,0,104,.LN95-ByteIO_GetBytes		# line 104, column 14
	movl	-8(%ebp),%eax
	cmpl	20(%ebp),%eax
	jne	.Lab48
.Lab49:
.LN96:
	.stabn  68,0,113,.LN96-ByteIO_GetBytes		# line 113, column 19
	movb	$1,BasicIO_s 
.LN97:
	.stabn  68,0,114,.LN97-ByteIO_GetBytes		# line 114, column 0
.LBE12:
	leave
	ret
	.Lab46 = 8
	.stabs "i:4",128,0,4,-8
	.stabs "len:p4",160,0,4,20
	.stabs "x:p24=s8start:*13,0,32;high:5,32,32;;",160,0,8,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB12-ByteIO_GetBytes
	.stabn 224,0,0,.LBE12-ByteIO_GetBytes
	.stabs "ByteIO_UndoGetByte:F16",36,0,0,ByteIO_UndoGetByte
	.align 4
ByteIO_UndoGetByte:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab54, %esp
.LN98:
	.stabn  68,0,95,.LN98-ByteIO_UndoGetByte		# line 95, column 1
.LBB13:
.LN99:
	.stabn  68,0,96,.LN99-ByteIO_UndoGetByte		# line 96, column 3
	movl	8(%ebp),%eax
	decl	ByteIO_s + 308(,%eax,4) 
.LN100:
	.stabn  68,0,97,.LN100-ByteIO_UndoGetByte		# line 97, column 16
	movb	$1,BasicIO_s 
.LN101:
	.stabn  68,0,98,.LN101-ByteIO_UndoGetByte		# line 98, column 0
.LBE13:
	leave
	ret
	.Lab54 = 4
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB13-ByteIO_UndoGetByte
	.stabn 224,0,0,.LBE13-ByteIO_UndoGetByte
	.stabs "ByteIO_GetByte:F16",36,0,0,ByteIO_GetByte
	.align 4
ByteIO_GetByte:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab55, %esp
.LN102:
	.stabn  68,0,84,.LN102-ByteIO_GetByte		# line 84, column 3
.LBB14:
.LN103:
	.stabn  68,0,85,.LN103-ByteIO_GetByte		# line 85, column 6
	movl	8(%ebp),%eax
	movl	ByteIO_s + 308(,%eax,4),%ebx
	movl	8(%ebp),%eax
	cmpl	ByteIO_s + 512(,%eax,4),%ebx
	jle	.Lab56
.Lab57:
.LN104:
	.stabn  68,0,86,.LN104-ByteIO_GetByte		# line 86, column 9
	pushl	8(%ebp)
	call	ByteIO_FillBuffer
	addl	$4, %esp
.LN105:
	.stabn  68,0,87,.LN105-ByteIO_GetByte		# line 87, column 9
	cmpb	$1,BasicIO_s
	je	.Lab58
.Lab59:
.LN106:
	.stabn  68,0,87,.LN106-ByteIO_GetByte		# line 87, column 34
	leave
	ret
.Lab58:
.Lab56:
.LN107:
	.stabn  68,0,89,.LN107-ByteIO_GetByte		# line 89, column 8
	movl	12(%ebp),%ebx
	movl	8(%ebp),%eax
	movl	ByteIO_s + 308(,%eax,4),%eax
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN108:
	.stabn  68,0,90,.LN108-ByteIO_GetByte		# line 90, column 6
	movl	8(%ebp),%eax
	incl	ByteIO_s + 308(,%eax,4) 
.LN109:
	.stabn  68,0,91,.LN109-ByteIO_GetByte		# line 91, column 19
	movb	$1,BasicIO_s 
.LN110:
	.stabn  68,0,92,.LN110-ByteIO_GetByte		# line 92, column 0
.LBE14:
	leave
	ret
	.Lab55 = 4
	.stabs "x:v13",160,0,1,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB14-ByteIO_GetByte
	.stabn 224,0,0,.LBE14-ByteIO_GetByte
	.stabs "ByteIO_Close:F16",36,0,0,ByteIO_Close
	.align 4
ByteIO_Close:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab60, %esp
.LN111:
	.stabn  68,0,71,.LN111-ByteIO_Close		# line 71, column 3
.LBB15:
.LN112:
	.stabn  68,0,72,.LN112-ByteIO_Close		# line 72, column 6
	movl	8(%ebp),%eax
	cmpb	$0,ByteIO_s + 51(%eax)
	je	.Lab61
.Lab62:
.LN113:
	.stabn  68,0,72,.LN113-ByteIO_Close		# line 72, column 29
	pushl	8(%ebp)
	call	ByteIO_PutBf
	addl	$4, %esp
.Lab61:
.LN114:
	.stabn  68,0,73,.LN114-ByteIO_Close		# line 73, column 6
	pushl	8(%ebp)
	call	BasicIO_Close
	addl	$4, %esp
.LN115:
	.stabn  68,0,74,.LN115-ByteIO_Close		# line 74, column 19
	movb	$1,BasicIO_s 
.LN116:
	.stabn  68,0,76,.LN116-ByteIO_Close		# line 76, column 6
	pushl	$1024
	movl	8(%ebp),%eax
	leal	ByteIO_s + 104(,%eax,4),%eax
	pushl	%eax
	call	Storage_DEALLOCATE
	addl	$8, %esp
.LN117:
	.stabn  68,0,77,.LN117-ByteIO_Close		# line 77, column 0
.LBE15:
	leave
	ret
	.Lab60 = 4
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB15-ByteIO_Close
	.stabn 224,0,0,.LBE15-ByteIO_Close
	.stabs "ByteIO_OpenOutput:F16",36,0,0,ByteIO_OpenOutput
	.align 4
ByteIO_OpenOutput:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab63, %esp
.LN118:
	.stabn  68,0,57,.LN118-ByteIO_OpenOutput		# line 57, column 3
.LBB16:
.LN119:
	.stabn  68,0,58,.LN119-ByteIO_OpenOutput		# line 58, column 6
	pushl	16(%ebp)
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	BasicIO_OpenOutput
	addl	$12, %esp
.LN120:
	.stabn  68,0,59,.LN120-ByteIO_OpenOutput		# line 59, column 6
	movl	8(%ebp),%eax
	cmpl	$0,(%eax)
	jge	.Lab66
.Lab65:
.LN121:
	.stabn  68,0,60,.LN121-ByteIO_OpenOutput		# line 60, column 22
	movb	$0,BasicIO_s 
	jmp	.Lab64
.Lab66:
.LN122:
	.stabn  68,0,62,.LN122-ByteIO_OpenOutput		# line 62, column 9
	pushl	$1024
	movl	8(%ebp),%eax
	movl	(%eax),%eax
	leal	ByteIO_s + 104(,%eax,4),%eax
	pushl	%eax
	call	Storage_ALLOCATE
	addl	$8, %esp
.LN123:
	.stabn  68,0,63,.LN123-ByteIO_OpenOutput		# line 63, column 20
	movl	8(%ebp),%eax
	movl	(%eax),%ebx
	movl	8(%ebp),%eax
	movl	(%eax),%eax
	movl	ByteIO_s + 104(,%eax,4),%eax
	movl	%eax,ByteIO_s + 308(,%ebx,4) 
.LN124:
	.stabn  68,0,64,.LN124-ByteIO_OpenOutput		# line 64, column 21
	movl	8(%ebp),%eax
	movl	(%eax),%ebx
	movl	8(%ebp),%eax
	movl	(%eax),%eax
	movl	ByteIO_s + 104(,%eax,4),%eax
	leal	1023(%eax),%eax
	movl	%eax,ByteIO_s + 512(,%ebx,4) 
.LN125:
	.stabn  68,0,65,.LN125-ByteIO_OpenOutput		# line 65, column 24
	movl	8(%ebp),%eax
	movl	(%eax),%eax
	movb	$1,ByteIO_s + 51(%eax) 
.LN126:
	.stabn  68,0,66,.LN126-ByteIO_OpenOutput		# line 66, column 22
	movb	$1,BasicIO_s 
.Lab64:
.LN127:
	.stabn  68,0,67,.LN127-ByteIO_OpenOutput		# line 67, column 0
.LBE16:
	leave
	ret
	.Lab63 = 4
	.stabs "name:p25=s8start:*2,0,32;high:5,32,32;;",160,0,8,12
	.stabs "file:v7",160,0,4,8
	.stabn 192,0,0,.LBB16-ByteIO_OpenOutput
	.stabn 224,0,0,.LBE16-ByteIO_OpenOutput
	.stabs "ByteIO_OpenInput:F16",36,0,0,ByteIO_OpenInput
	.align 4
ByteIO_OpenInput:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab67, %esp
.LN128:
	.stabn  68,0,43,.LN128-ByteIO_OpenInput		# line 43, column 3
.LBB17:
.LN129:
	.stabn  68,0,44,.LN129-ByteIO_OpenInput		# line 44, column 6
	pushl	16(%ebp)
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	BasicIO_OpenInput
	addl	$12, %esp
.LN130:
	.stabn  68,0,45,.LN130-ByteIO_OpenInput		# line 45, column 6
	movl	8(%ebp),%eax
	cmpl	$0,(%eax)
	jge	.Lab70
.Lab69:
.LN131:
	.stabn  68,0,46,.LN131-ByteIO_OpenInput		# line 46, column 22
	movb	$0,BasicIO_s 
	jmp	.Lab68
.Lab70:
.LN132:
	.stabn  68,0,48,.LN132-ByteIO_OpenInput		# line 48, column 9
	pushl	$1024
	movl	8(%ebp),%eax
	movl	(%eax),%eax
	leal	ByteIO_s + 104(,%eax,4),%eax
	pushl	%eax
	call	Storage_ALLOCATE
	addl	$8, %esp
.LN133:
	.stabn  68,0,49,.LN133-ByteIO_OpenInput		# line 49, column 21
	movl	8(%ebp),%eax
	movl	(%eax),%ecx
	movl	8(%ebp),%eax
	movl	(%eax),%ebx
	movl	$1,%eax
 	addl	ByteIO_s + 104(,%ebx,4),%eax 
	movl	%eax,ByteIO_s + 308(,%ecx,4) 
.LN134:
	.stabn  68,0,50,.LN134-ByteIO_OpenInput		# line 50, column 21
	movl	8(%ebp),%eax
	movl	(%eax),%ebx
	movl	8(%ebp),%eax
	movl	(%eax),%eax
	movl	ByteIO_s + 104(,%eax,4),%eax
	movl	%eax,ByteIO_s + 512(,%ebx,4) 
.LN135:
	.stabn  68,0,51,.LN135-ByteIO_OpenInput		# line 51, column 24
	movl	8(%ebp),%eax
	movl	(%eax),%eax
	movb	$0,ByteIO_s + 51(%eax) 
.LN136:
	.stabn  68,0,52,.LN136-ByteIO_OpenInput		# line 52, column 22
	movb	$1,BasicIO_s 
.Lab68:
.LN137:
	.stabn  68,0,53,.LN137-ByteIO_OpenInput		# line 53, column 0
.LBE17:
	leave
	ret
	.Lab67 = 4
	.stabs "name:p26=s8start:*2,0,32;high:5,32,32;;",160,0,8,12
	.stabs "file:v7",160,0,4,8
	.stabn 192,0,0,.LBB17-ByteIO_OpenInput
	.stabn 224,0,0,.LBE17-ByteIO_OpenInput
	.stabs "ByteIO:F16",36,0,0,ByteIO
	.align 4
ByteIO:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab71, %esp
.LN138:
	.stabn  68,0,237,.LN138-ByteIO		# line 237, column 1
.LBB18:
.LN139:
	.stabn  68,0,238,.LN139-ByteIO		# line 238, column 0
.LBE18:
	leave
	ret
	.Lab71 = 4
	.stabs "BUFFSIZE:c=i1024",128,0,0,0
	.stabs "MAXFILE:c=i50",128,0,0,0
	.stabn 192,0,0,.LBB18-ByteIO
	.stabn 224,0,0,.LBE18-ByteIO
	.stabs "ByteIO_s:Gs716BLAST:27=ar4;0;50;15,4096,1632;BPOS:27,2464,1632;BFIRST:27,832,1632;ISOUTPUT:28=ar4;0;50;1,408,408;ENDOFFILE:29=ar4;0;50;1,0,408;;",32,0,0,0
