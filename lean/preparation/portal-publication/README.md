# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Non-shortening conjecture for the one-wall hypereclectic spin chain

## Original statement

    Consider the static sector of the one-wall hypereclectic spin chain. Its elementary states are words of length $L$ with a fixed $3$ at the final site, exactly $M-1$ letters $2$, and exactly $L-M$ letters $1$. The level of a word is the number of ordered pairs of sites $i<j$ with a $2$ at $i$ and a $1$ at $j$. Write $W_S^{L,M}$ for the rational vector space spanned by the elementary states of level $S$, and set $d_S=\dim_{\mathbb Q} W_S^{L,M}$.
    
    Let $H$ send an elementary state to the sum of the states obtained by replacing one adjacent $21$ by $12$, with one term per eligible bond, and extend it linearly over $\mathbb Q$. Each move lowers the level by one. For all natural numbers $L,M,S,k$ with $1\le M\le L$ and $0\le k\le S$, prove that the map $H^k:W_S^{L,M}\to W_{S-k}^{L,M}$ has maximal rank.
    
    $$
    \operatorname{rank}_{\mathbb Q}\!\left(H^k\colon W_S^{L,M}\to W_{S-k}^{L,M}\right)
    =\min(d_S,d_{S-k}).
    $$

## Source or original work

    Ahn, Corcoran and Staudacher, Combinatorial Solution of the Eclectic Spin Chain, arXiv:2112.04506v1, Appendix A, p. 24, Eq. (A.4).

## Definitions and assumptions

    The single wall is fixed at site $L$ and the coupling is normalized to $1$. The adjacent bonds are among the first $L-1$ sites. A level with no elementary states gives the zero space, and $H^0$ is the identity.
