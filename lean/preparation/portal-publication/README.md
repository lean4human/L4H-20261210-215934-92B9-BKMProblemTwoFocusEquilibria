# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do focus equilibria occur in the BKM Benenti reductions?

## Original statement

    Determine whether the Benenti reductions defined below admit a rank-zero focus equilibrium. In other words, does there exist an admissible choice of dimensions and polynomials, and a phase point $a$ in the resulting system, such that $dH_i(a)=0$ for every $0\le i<N$ and the span of the quadratic parts of the $H_i$ at $a$ has nondegenerate Williamson type with at least one focus–focus block?
    
    Here nondegenerate Williamson type means that some real linear symplectic coordinates on the tangent space at $a$ put that span into the direct sum of elliptic, hyperbolic, and focus–focus blocks. Each focus–focus block has two coordinate pairs and the generators $q_1p_1+q_2p_2$ and $q_1p_2-q_2p_1$ on its own coordinates.

## Source or original work

    Alexey V. Bolsinov, Andrey Yu. Konyaev, and Vladimir S. Matveev. Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry. arXiv:2611.39065v1, 28 November 2026. Section 3, pp. 20–21, Problem 2, second bullet, final question on p. 21. Companion reductions in equations (18)–(24).

## Definitions and assumptions

    Let $N,n\ge 1$ and let $w=(w_1,\ldots,w_N)\in\mathbb R^N$ be the real companion coordinates. Set $w_0=1$ and $w_j=0$ for $j<0$. The companion matrix $M(w)$ has first column $(-w_1,\ldots,-w_N)^{\mathsf T}$, ones just above the main diagonal, and zeros elsewhere. The contravariant metric in equation (19) has entries $g^{ij}(w)=w_{i+j-N-1}$ for $1\le i,j\le N$.
    
    Use the separation function from equation (24)
    $$
    f(t)=\frac{c(t)}{m(t)},\qquad
    c(t)=t^{2N+n}+\sum_{j=2}^{2N+n}c_jt^{2N+n-j},
    \qquad 0\ne m\in\mathbb R[t],\quad \deg m\le n.
    $$
    The coefficients $c_j$ are arbitrary real constants. Write $f=\widehat c/\widehat m$ after cancelling common factors. The real configuration domain consists of all $w$ for which $\widehat m$ vanishes at no complex eigenvalue of $M(w)$. The phase space is the cotangent bundle of this domain with canonical symplectic form $\omega=\sum_{i=1}^N dw_i\wedge dp_i$.
    
    Define $S=f(M)=\widehat c(M)\widehat m(M)^{-1}=\sum_{i=0}^{N-1}g_{i+1}(w)M^{N-1-i}$. Equivalently, for $\chi_w(t)=\det(tI-M(w))$ the polynomial $R_w(t)=\sum_{i=0}^{N-1}g_{i+1}(w)t^{N-1-i}$ is the unique polynomial of degree less than $N$ satisfying $\widehat mR_w\equiv\widehat c\pmod{\chi_w}$. This congruence uses the full characteristic polynomial, including all eigenvalue multiplicities.
    
    With $A_\lambda=\operatorname{adj}(\lambda I-M)=\sum_{i=0}^{N-1}\lambda^{N-1-i}A_i$, use the commuting integrals
    $$
    H_i(w,p)=\tfrac12g^{-1}(A_i^*p,p)+g_{i+1}(w),\qquad 0\le i<N.
    $$
    The Hamiltonian in equation (21) is $H=H_0$.
