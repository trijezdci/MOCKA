/* BitShift.s - 8, 16, 32, and 64-bit shift primitives for SYSTEM.SHL/SHR/ASHR */

	.globl	Shl8_
	.globl	Shr8_
	.globl	AShr8_
	.globl	Shl16_
	.globl	Shr16_
	.globl	AShr16_
	.globl	Shl32_
	.globl	Shr32_
	.globl	AShr32_
	.globl	Shl64_
	.globl	Shr64_
	.globl	AShr64_

	.text
  .globl Shl8, Shr8, AShr8, Shl16, Shr16, AShr16
  .globl Shl32, Shr32, AShr32, Shl64, Shr64, AShr64
  .set Shl8, Shl8_
  .set Shr8, Shr8_
  .set AShr8, AShr8_
  .set Shl16, Shl16_
  .set Shr16, Shr16_
  .set AShr16, AShr16_
  .set Shl32, Shl32_
  .set Shr32, Shr32_
  .set AShr32, AShr32_
  .set Shl64, Shl64_
  .set Shr64, Shr64_
  .set AShr64, AShr64_

	.align	4

/* Shl8_(val : BYTE; shift : CARDINAL) : BYTE */
Shl8_:
	movl	8(%esp), %ecx
	cmpl	$8, %ecx
	jae	.Lzero8
	movzbl	4(%esp), %eax
	shlb	%cl, %al
	movzbl	%al, %eax
	ret
.Lzero8:
	xorl	%eax, %eax
	ret

	.align	4
/* Shr8_(val : BYTE; shift : CARDINAL) : BYTE */
Shr8_:
	movl	8(%esp), %ecx
	cmpl	$8, %ecx
	jae	.Lzero8
	movzbl	4(%esp), %eax
	shrb	%cl, %al
	ret

	.align	4
/* AShr8_(val : BYTE; shift : CARDINAL) : BYTE */
AShr8_:
	movl	8(%esp), %ecx
	movsbl	4(%esp), %eax
	cmpl	$8, %ecx
	jae	.Lasign8
	sarb	%cl, %al
	movzbl	%al, %eax
	ret
.Lasign8:
	sarl	$31, %eax
	movzbl	%al, %eax
	ret

	.align	4
/* Shl16_(val : CARDINAL16; shift : CARDINAL) : CARDINAL16 */
Shl16_:
	movl	8(%esp), %ecx
	cmpl	$16, %ecx
	jae	.Lzero16
	movzwl	4(%esp), %eax
	shlw	%cl, %ax
	movzwl	%ax, %eax
	ret
.Lzero16:
	xorl	%eax, %eax
	ret

	.align	4
/* Shr16_(val : CARDINAL16; shift : CARDINAL) : CARDINAL16 */
Shr16_:
	movl	8(%esp), %ecx
	cmpl	$16, %ecx
	jae	.Lzero16
	movzwl	4(%esp), %eax
	shrw	%cl, %ax
	ret

	.align	4
/* AShr16_(val : CARDINAL16; shift : CARDINAL) : CARDINAL16 */
AShr16_:
	movl	8(%esp), %ecx
	movswl	4(%esp), %eax
	cmpl	$16, %ecx
	jae	.Lasign16
	sarw	%cl, %ax
	movzwl	%ax, %eax
	ret
.Lasign16:
	sarl	$31, %eax
	movzwl	%ax, %eax
	ret

	.align	4
/* Shl32_(val : CARDINAL32; shift : CARDINAL) : CARDINAL32 */
Shl32_:
	movl	8(%esp), %ecx
	cmpl	$32, %ecx
	jae	.Lzero32
	movl	4(%esp), %eax
	shll	%cl, %eax
	ret
.Lzero32:
	xorl	%eax, %eax
	ret

	.align	4
/* Shr32_(val : CARDINAL32; shift : CARDINAL) : CARDINAL32 */
Shr32_:
	movl	8(%esp), %ecx
	cmpl	$32, %ecx
	jae	.Lzero32
	movl	4(%esp), %eax
	shrl	%cl, %eax
	ret

	.align	4
/* AShr32_(val : CARDINAL32; shift : CARDINAL) : CARDINAL32 */
AShr32_:
	movl	8(%esp), %ecx
	movl	4(%esp), %eax
	cmpl	$32, %ecx
	jae	.Lasign32
	sarl	%cl, %eax
	ret
.Lasign32:
	sarl	$31, %eax
	ret

	.align	4
/* Shl64_(val : CARDINAL64; shift : CARDINAL) : CARDINAL64 */
Shl64_:
	movl	12(%esp), %ecx
	cmpl	$64, %ecx
	jae	.Lzero64
	movl	4(%esp), %eax
	movl	8(%esp), %edx
	cmpl	$32, %ecx
	jae	.Lshl64_hi
	shldl	%cl, %eax, %edx
	shll	%cl, %eax
	ret
.Lshl64_hi:
	subl	$32, %ecx
	movl	%eax, %edx
	shll	%cl, %edx
	xorl	%eax, %eax
	ret
.Lzero64:
	xorl	%eax, %eax
	xorl	%edx, %edx
	ret

	.align	4
/* Shr64_(val : CARDINAL64; shift : CARDINAL) : CARDINAL64 */
Shr64_:
	movl	12(%esp), %ecx
	cmpl	$64, %ecx
	jae	.Lzero64
	movl	4(%esp), %eax
	movl	8(%esp), %edx
	cmpl	$32, %ecx
	jae	.Lshr64_lo
	shrdl	%cl, %edx, %eax
	shrl	%cl, %edx
	ret
.Lshr64_lo:
	subl	$32, %ecx
	movl	%edx, %eax
	shrl	%cl, %eax
	xorl	%edx, %edx
	ret

	.align	4
/* AShr64_(val : CARDINAL64; shift : CARDINAL) : CARDINAL64 */
AShr64_:
	movl	12(%esp), %ecx
	movl	4(%esp), %eax
	movl	8(%esp), %edx
	cmpl	$64, %ecx
	jae	.Lashr64_all
	cmpl	$32, %ecx
	jae	.Lashr64_lo
	shrdl	%cl, %edx, %eax
	sarl	%cl, %edx
	ret
.Lashr64_lo:
	subl	$32, %ecx
	movl	%edx, %eax
	sarl	%cl, %eax
	sarl	$31, %edx
	ret
.Lashr64_all:
	sarl	$31, %edx
	movl	%edx, %eax
	ret
# EOF
