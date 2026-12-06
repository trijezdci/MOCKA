/* ------------------------------------------------------------------------ *
 * MOCKA Modula-2 Compiler System, Version 1807                             *
 *                                                                          *
 * Copyright (C) 1988-2000 by                                               *
 *  GMD Gesellschaft fuer Mathematik und Datenverarbeitung,                 *
 *  Ehemalige GMD Forschungsstelle an der Uni Karlsruhe;                    *
 *  [EN] German National Research Center for Computer Science,              *
 *  Former GMD Research Lab at the University of Karlsruhe.                 *
 *                                                                          *
 * Copyright (C) 2001-2018 by                                               *
 *  Fraunhofer-Gesellschaft zur Foerderung der angewandten Forschung;       *
 *  [EN] Fraunhofer Society for the Advancement of Applied Research.        *
 * ------------------------------------------------------------------------ */


/* ************************************************************************ *
 * MOCKA Runtime System for Intel 80386/80387 (Status: 2026-12-01)          *
 *                                                                          *
 * Original Author: Holger Hopp                                             *
 * Later Maintainers: Christian Maurer (2006), Benjamin Kowarsch (2026)     *
 * ************************************************************************ */

	MaxDisplay_  = 16
	DisplaySize_ = 4 * MaxDisplay_
	stderr_	     = 2

	.globl	_M2ROOT  # Imports
	.globl	write
	.globl	abort
	.globl	__errno_location

	.globl	main     # Exports
	.globl	GetArgs
	.globl	GetEnv
	.globl	ErrNo
	.globl	exit_
	.globl	ReturnErr_
	.globl	BoundErr_
	.globl	CaseErr_
	.globl	Transfer_
	.globl	NewProcess_
	.globl	RealOne_
	.globl	RealLog2e_
	.globl	RealLn2_
	.globl	TwoExp31_
	.globl	TwoExp32_
	.globl	TwoExp64_
	.globl	TwoExp63_

# 64-bit operations
	.globl	Mul64_
	.globl	DivU64_
	.globl	ModU64_
	.globl	DivS64_
	.globl	ModS64_

# Cardinal LOG2 / POW2 / LOG10 / POW10
	.globl	Log2_16_
	.globl	Log2_32_
	.globl	Log2_64_
	.globl	Pow2_16_
	.globl	Pow2_32_
	.globl	Pow2_64_
	.globl	Log10_16_
	.globl	Log10_32_
	.globl	Log10_64_
	.globl	Pow10_16_
	.globl	Pow10_32_
	.globl	Pow10_64_

	.comm	argv_, 4
	.comm	argc_, 4
	.comm	env_, 4
	.comm	DISPLAY_, DisplaySize_
	.comm	spsave_, 4
	.comm	ebxsave_, 4
	.comm	fpucw_round_to_nearest,2	# used in MathLib.exp
	.comm	fpucw_round_to_zero,2		# used in TRUNC, LREAL.LTRUNC
	.comm	fpucw_round_to_inf,2		# not used
	.comm	fpucw_round_to_neginf,2		# used in MathLib.entier

main:
	pushl	%ebp
	movl	%ebx, ebxsave_		# ebx must be restored
	movl	%esp, %ebp

	movl	%esp, spsave_		# save stack pointer

	movl	8(%ebp),%eax		# save arguments of main
	movl	%eax,argc_
	movl	12(%ebp),%eax
	movl	%eax,argv_
	movl	16(%ebp),%eax
	movl	%eax,env_

	fnstcw	fpucw_round_to_nearest	# save fpu control words
	movw	fpucw_round_to_nearest,%ax
	andw	$0xf3ff,%ax
	movw	%ax,fpucw_round_to_nearest
	orw	$0x0400,%ax
	movw	%ax,fpucw_round_to_neginf
	orw	$0x0c00,%ax
	movw	%ax,fpucw_round_to_zero
	andw	$0xfbff,%ax
	movw	%ax,fpucw_round_to_inf
	fldcw	fpucw_round_to_zero	# this is default for MOCKA

	call	_M2ROOT
	
.Lret_:
	movl	ebxsave_,%ebx
	movl	$0,%eax
	pushl	%eax
	call	exit
	leave
	ret

# IMPLEMENTATION MODULE Arguments
# PROCEDURE GetArgs (VAR argc: SHORTCARD; VAR argv: ADDRESS)
GetArgs:	
	movl	4(%esp),%eax
	movl	argc_,%ebx
	movl	%ebx,(%eax)
	movl	8(%esp),%eax
	movl	argv_,%ebx
	movl	%ebx,(%eax)
	ret

# PROCEDURE GetEnv (VAR env: ADDRESS)
GetEnv: 
	movl	4(%esp),%eax
	movl	env_,%ebx
	movl	%ebx,(%eax)
	ret

# IMPLEMENTATION MODULE ErrNumbers
# PROCEDURE ErrNo () : SHORTCARD;
ErrNo:
	call	__errno_location	# Ch. Maurer, 8.8.06
	movl	(%eax),%eax
	ret

# IMPLEMENTATION MODULE SYSTEM
# PROCEDURE HALT
exit_: 
	movl spsave_, %esp
	movl spsave_, %ebp
	jmp .Lret_

# PROCEDURE TRANSFER (VAR from, to: ADDRESS)
Transfer_:
	movl	4(%esp),%eax		# eax := from
	movl	8(%esp),%ebx		# ebx := to
	
	pushl	%ebp			# save base pointer

	subl	$DisplaySize_,%esp	# save display vector
	movl	$MaxDisplay_,%ecx
	movl	$DISPLAY_,%esi
	movl	%esp,%edi
	cld
	repz
	movsl

	movl	%esp,(%eax)		# switch stack pointer
	movl	(%ebx),%esp

	movl	$MaxDisplay_,%ecx	# get display vector
	movl	%esp,%esi
	movl	$DISPLAY_,%edi
	cld
	repz
	movsl
	addl	$DisplaySize_,%esp

	popl	%ebp			# get base pointer	
	
	ret				# switch to to process

# PROCEDURE NEWPROCESS (p: PROC; a: ADDRESS; s: CARDINAL; VAR co: ADDRESS)
NewProcess_:
	movl	8(%esp),%eax		# eax := a (Start of Workspace)

	addl	12(%esp),%eax		# eax := a + s (End of Workspace)
	andl	$-4,%eax		# align End of Workspace

	movl	$exit_,-4(%eax)		# Exit of Coroutine

	movl	4(%esp),%ebx		# Start of Procedure
	movl	%ebx,-8(%eax)

	movl	$MaxDisplay_,%ecx	# copy display vector
	movl	$DISPLAY_,%esi
	leal	-12-DisplaySize_(%eax),%edi
	movl	16(%esp),%edx		# edx := address of result co
	movl	%edi,(%edx)		# result
	cld
	repz
	movsl

	ret

# 64-bit integer arithmetic helpers
#  i386 cdecl: (a_lo, a_hi, b_lo, b_hi) -> %edx:%eax

# Mul64_: 64x64 -> 64-bit multiplication
#   same low 64 bits for signed & unsigned
Mul64_:
	pushl	%ebx
	movl	8(%esp), %eax    # a_lo
	mull	16(%esp)         # edx:eax = a_lo * b_lo
	movl	%eax, %ecx       # res_lo
	movl	%edx, %ebx       # res_hi
	movl	12(%esp), %eax   # a_hi
	imull	16(%esp), %eax   # a_hi * b_lo
	addl	%eax, %ebx
	movl	8(%esp), %eax		 # a_lo
	imull	20(%esp), %eax	 # a_lo * b_hi
	addl	%eax, %ebx
	movl	%ecx, %eax
	movl	%ebx, %edx
	popl	%ebx
	ret

# UDivMod64_: internal helper; input a=(%edx:%eax), b=(%edi:%esi);
#   returns quotient in %edx:%eax, remainder in %ecx:%ebx
UDivMod64_:
	movl	%edi, %ecx
	orl	%esi, %ecx
	jnz	.Ludiv_nonzero
	xorl	%ebx, %ebx
	divl	%ebx        # trigger hardware divide-by-zero trap
.Ludiv_nonzero:
	pushl	%ebp
	xorl	%ebx, %ebx  # rem_lo = 0
	xorl	%ecx, %ecx  # rem_hi = 0
	movl	$64, %ebp   # 64 bit iterations
.Ludiv_loop:
	shll	$1, %eax    # shift a left by 1 into carry
	rcll	$1, %edx
	rcll	$1, %ebx    # shift carry into rem
	rcll	$1, %ecx
	cmpl	%edi, %ecx  # compare rem with b
	jb	.Ludiv_next
	ja	.Ludiv_sub
	cmpl	%esi, %ebx
	jb	.Ludiv_next
.Ludiv_sub:
	subl	%esi, %ebx  # rem -= b
	sbbl	%edi, %ecx
	incl	%eax        # set quotient bit 0
.Ludiv_next:
	decl	%ebp
	jnz	.Ludiv_loop
	popl	%ebp
	ret

DivU64_:
	pushl	%ebx
	pushl	%esi
	pushl	%edi
	movl	16(%esp), %eax
	movl	20(%esp), %edx
	movl	24(%esp), %esi
	movl	28(%esp), %edi
	call	UDivMod64_
	popl	%edi
	popl	%esi
	popl	%ebx
	ret

ModU64_:
	pushl	%ebx
	pushl	%esi
	pushl	%edi
	movl	16(%esp), %eax
	movl	20(%esp), %edx
	movl	24(%esp), %esi
	movl	28(%esp), %edi
	call	UDivMod64_
	movl	%ebx, %eax
	movl	%ecx, %edx
	popl	%edi
	popl	%esi
	popl	%ebx
	ret

# PIM3 signed DIV
#  truncates toward zero, matching x86 idivl
DivS64_:
	pushl	%ebx
	pushl	%esi
	pushl	%edi
	pushl	%ebp
	movl	20(%esp), %eax  # a_lo
	movl	24(%esp), %edx  # a_hi
	movl	28(%esp), %esi  # b_lo
	movl	32(%esp), %edi  # b_hi
	movl	%edx, %ebp
	xorl	%edi, %ebp      # sign(a) XOR sign(b) in bit 31
	testl	%edx, %edx
	jns	.Ldivs_apos
	negl	%eax
	adcl	$0, %edx
	negl	%edx
.Ldivs_apos:
	testl	%edi, %edi
	jns	.Ldivs_bpos
	negl	%esi
	adcl	$0, %edi
	negl	%edi
.Ldivs_bpos:
	call	UDivMod64_      # q in %edx:%eax, rem in %ecx:%ebx
	testl	%ebp, %ebp
	jns	.Ldivs_done
	negl	%eax
	adcl	$0, %edx
	negl	%edx
.Ldivs_done:
	popl	%ebp
	popl	%edi
	popl	%esi
	popl	%ebx
	ret

# PIM3 signed MOD
#  returns remainder with sign of dividend, matching x86 idivl
ModS64_:
	pushl	%ebx
	pushl	%esi
	pushl	%edi
	pushl	%ebp
	movl	20(%esp), %eax		# a_lo
	movl	24(%esp), %edx		# a_hi
	movl	28(%esp), %esi		# b_lo
	movl	32(%esp), %edi		# b_hi
	movl	%edx, %ebp		# sign(a) in bit 31
	testl	%edx, %edx
	jns	.Lmods_apos
	negl	%eax
	adcl	$0, %edx
	negl	%edx
.Lmods_apos:
	testl	%edi, %edi
	jns	.Lmods_bpos
	negl	%esi
	adcl	$0, %edi
	negl	%edi
.Lmods_bpos:
	call	UDivMod64_		# q in %edx:%eax, rem in %ecx:%ebx
	movl	%ebx, %eax
	movl	%ecx, %edx
	testl	%ebp, %ebp
	jns	.Lmods_done
	negl	%eax
	adcl	$0, %edx
	negl	%edx
.Lmods_done:
	popl	%ebp
	popl	%edi
	popl	%esi
	popl	%ebx
	ret

# Cardinal LOG2 / POW2 / LOG10 / POW10 helpers

Log2_16_:
	movzwl	4(%esp), %eax
	testl	%eax, %eax
	jnz	.Llog2_16_ok
	xorl	%ebx, %ebx
	divl	%ebx
.Llog2_16_ok:
	bsrl	%eax, %eax
	ret

Log2_32_:
	movl	4(%esp), %eax
	testl	%eax, %eax
	jnz	.Llog2_32_ok
	xorl	%ebx, %ebx
	divl	%ebx
.Llog2_32_ok:
	bsrl	%eax, %eax
	ret

Log2_64_:
	movl	8(%esp), %edx		# x_hi
	testl	%edx, %edx
	jnz	.Llog2_64_hi
	movl	4(%esp), %eax		# x_lo
	testl	%eax, %eax
	jnz	.Llog2_64_lo
	xorl	%ebx, %ebx
	divl	%ebx
.Llog2_64_lo:
	bsrl	%eax, %eax
	xorl	%edx, %edx
	ret
.Llog2_64_hi:
	bsrl	%edx, %eax
	addl	$32, %eax
	xorl	%edx, %edx
	ret

Pow2_16_:
	movzwl	4(%esp), %ecx
	cmpl	$16, %ecx
	jae	BoundErr_
	movl	$1, %eax
	shll	%cl, %eax
	ret

Pow2_32_:
	movl	4(%esp), %ecx
	cmpl	$32, %ecx
	jae	BoundErr_
	movl	$1, %eax
	shll	%cl, %eax
	ret

Pow2_64_:
	cmpl	$0, 8(%esp)		# n_hi != 0 -> overflow
	jne	BoundErr_
	movl	4(%esp), %ecx		# n_lo
	cmpl	$64, %ecx
	jae	BoundErr_
	cmpl	$32, %ecx
	jae	.Lpow2_64_hi
	movl	$1, %eax
	shll	%cl, %eax
	xorl	%edx, %edx
	ret
.Lpow2_64_hi:
	subl	$32, %ecx
	xorl	%eax, %eax
	movl	$1, %edx
	shll	%cl, %edx
	ret

Pow10_16_:
	movzwl	4(%esp), %ecx
	cmpl	$4, %ecx
	ja	BoundErr_
	movl	Pow10Table_(,%ecx,8), %eax
	ret

Pow10_32_:
	movl	4(%esp), %ecx
	cmpl	$9, %ecx
	ja	BoundErr_
	movl	Pow10Table_(,%ecx,8), %eax
	ret

Pow10_64_:
	cmpl	$0, 8(%esp)		# n_hi != 0 -> overflow
	jne	BoundErr_
	movl	4(%esp), %ecx		# n_lo
	cmpl	$19, %ecx
	ja	BoundErr_
	movl	Pow10Table_(,%ecx,8), %eax
	movl	Pow10Table_+4(,%ecx,8), %edx
	ret

Log10_16_:
	movzwl	4(%esp), %eax
	testl	%eax, %eax
	jnz	.Llog10_32_work
	xorl	%ebx, %ebx
	divl	%ebx

Log10_32_:
	movl	4(%esp), %eax
	testl	%eax, %eax
	jnz	.Llog10_32_work
	xorl	%ebx, %ebx
	divl	%ebx
.Llog10_32_work:
	bsrl	%eax, %ecx
	imull	$1233, %ecx, %ecx
	shrl	$12, %ecx		# floor(log2(x) * 0.30103)
	cmpl	$9, %ecx
	jae	.Llog10_32_ret
	cmpl	Pow10Table_+8(,%ecx,8), %eax
	jb	.Llog10_32_ret
	incl	%ecx
.Llog10_32_ret:
	movl	%ecx, %eax
	ret

Log10_64_:
	pushl	%ebx
	movl	8(%esp), %eax		# x_lo
	movl	12(%esp), %edx		# x_hi
	movl	%eax, %ecx
	orl	%edx, %ecx
	jnz	.Llog10_64_ok
	xorl	%ebx, %ebx
	divl	%ebx
.Llog10_64_ok:
	testl	%edx, %edx
	jnz	.Llog10_64_hi
	bsrl	%eax, %ecx
	jmp	.Llog10_64_est
.Llog10_64_hi:
	bsrl	%edx, %ecx
	addl	$32, %ecx
.Llog10_64_est:
	imull	$1233, %ecx, %ecx
	shrl	$12, %ecx		# floor(log2(x) * 0.30103)
	cmpl	$19, %ecx
	jae	.Llog10_64_ret
	movl	Pow10Table_+12(,%ecx,8), %ebx	# Pow10Table[k+1].hi
	cmpl	%ebx, %edx
	jb	.Llog10_64_ret
	ja	.Llog10_64_inc
	cmpl	Pow10Table_+8(,%ecx,8), %eax	# Pow10Table[k+1].lo
	jb	.Llog10_64_ret
.Llog10_64_inc:
	incl	%ecx
.Llog10_64_ret:
	movl	%ecx, %eax
	xorl	%edx, %edx
	popl	%ebx
	ret

	.data
	.align	8
Pow10Table_:
	.long	1, 0  # 10^0
	.long	10, 0  # 10^1
	.long	100, 0  # 10^2
	.long	1000, 0  # 10^3
	.long	10000, 0  # 10^4
	.long	100000, 0  # 10^5
	.long	1000000, 0  # 10^6
	.long	10000000, 0  # 10^7
	.long	100000000, 0  # 10^8
	.long	1000000000, 0  # 10^9
	.long	1410065408, 2  # 10^10
	.long	1215752192, 23  # 10^11
	.long	-727379968, 232  # 10^12
	.long	1316134912, 2328  # 10^13
	.long	276447232, 23283  # 10^14
	.long	-1530494976, 232830  # 10^15
	.long	1874919424, 2328306  # 10^16
	.long	1569325056, 23283064  # 10^17
	.long	-1486618624, 232830643  # 10^18
	.long	-1981284352, 2328306436  # 10^19
	.text

# RunTimeChecks

	.data
returnerr_:
	.ascii	"\012**** RUNTIME ERROR  missing return from function\n\0"
returnerrsize_ = . - returnerr_
bounderr_:
	.ascii "\012**** RUNTIME ERROR  bound check error\n\0"
bounderrsize_ = . - bounderr_
caseerr_:
	.ascii "\012**** RUNTIME ERROR  case expression out of range\n\0"
caseerrsize_ = . - caseerr_
	.text

ReturnErr_:     
	pushl	$returnerrsize_
	pushl	$returnerr_
RuntimeErr_:
	pushl	$stderr_
	call	write
	addl	$12,%esp
	#call	abort
	mov	$0,%ebx
	divl	%ebx
	ret

BoundErr_:  
	pushl	$bounderrsize_
	pushl	$bounderr_
	jmp	RuntimeErr_

CaseErr_: 
	pushl	$caseerrsize_
	pushl	$caseerr_
	jmp	RuntimeErr_
	
	.data
	.align	4
RealOne_:
	.single	0r0.1E1
	.align	8
RealLog2e_:
	.double	0r0.144269504088896340737E1
RealLn2_:
	.double	0r0.69314718055994530941E0
TwoExp32_:
	.double	0r0.4294967296E10
TwoExp31_:
	.double	0r0.2147483648E10
TwoExp64_:
	.double	0r0.18446744073709551616E20
TwoExp63_:
	.double	0r0.9223372036854775808E19

# EOF
