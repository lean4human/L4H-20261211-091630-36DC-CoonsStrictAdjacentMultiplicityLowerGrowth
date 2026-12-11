# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do lower growth exponents of radix partitions strictly increase with the multiplicity bound?

## Original statement

    Let $\ell$ and $k$ be natural numbers with $\ell\ge2$ and $k\ge\ell-1$. For each $n\in\mathbb N$, let $b_{k,\ell}(n)$ be the number of finitely supported sequences $(a_i)_{i\ge0}$ of natural numbers with $a_i\le k$ for every $i$ and $\sum_{i\ge0}a_i\ell^i=n$. Each sequence counts once.
    
    Define the lower growth exponent using every natural input in each tail.
    
    $$
    L(k,\ell)=\liminf_{\substack{n\to\infty\\ n\in\mathbb N}}\frac{\log b_{k,\ell}(n)}{\log n}
    =\sup_{\substack{N\in\mathbb N\\N\ge2}}\ \inf_{\substack{n\in\mathbb N\\n\ge N}}
    \frac{\log b_{k,\ell}(n)}{\log n}.
    $$
    
    Does the following strict inequality hold for every natural radix $\ell\ge2$ and every natural bound $k\ge\ell-1$?
    
    $$
    L(k,\ell)<L(k+1,\ell) \,?
    $$

## Source or original work

    Michael Coons posed this follow-up in Section Three, Further remarks, on printed page seven of his 2026 preprint on the Calkin and Wilf partition problems. The counting convention appears at the start of Sections One and Two.

## Definitions and assumptions

    Ordinary base expansions give $b_{k,\ell}(n)\ge1$ in the stated range. The logarithms are real natural logarithms, evaluated only at inputs $n\ge2$ in the tails. The infima and supremum are taken in the extended real numbers. The stated range includes the binary radix with multiplicity bound one.
