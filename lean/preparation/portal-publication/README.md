# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s parity conjecture for OEIS A232686

## Original statement

    Let $A(x)\in\mathbb{Q}[[x]]$ be the unique formal power series satisfying
    $$A(0)=1,\qquad A'(x)=\bigl(A(xA'(x))\bigr)^2.$$
    Define the exponential generating function coefficients by
    $$a(n)=n!\,[x^n]A(x)\qquad(n\in\mathbb{N}).$$
    Hanna conjectures that $a(n)\equiv 0\pmod{2}$ for every $n\ge 2$.

## Source or original work

    Paul D. Hanna, OEIS A232686, first congruence under %C “CONJECTURES.” Hanna added it in revision 3 on December 3, 2013.

## Definitions and assumptions

    Here $\mathbb{N}$ starts at $0$, $A'$ is the formal derivative, and $[x^n]$ extracts the ordinary coefficient. The inner series $xA'(x)$ has zero constant term, so the substitution is formal. The Lean statement includes existence and uniqueness of $A$ and requires the rational numbers $n!\,[x^n]A(x)$ at every index to be the images of integers $a(n)\in\mathbb{Z}$. The congruence is divisibility by $2$ in $\mathbb{Z}$.
