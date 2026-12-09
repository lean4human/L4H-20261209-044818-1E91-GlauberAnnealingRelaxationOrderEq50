# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Luo–Zhen–Liu–Ebler–Dahlsten Conjecture on Relaxation-Time Order in Glauber Annealing (Eq. 50)

## Original statement

    In Glauber simulated annealing, write $P=P(\beta_{k+1})$ for the transition from step $k$ to step $k+1$. Let $E_p,E'_p$ be the mean energies of $p(k),p(k+1)$ and let $E_\gamma,E'_\gamma$ be the mean energies of the Gibbs distributions at those two steps. At a step with $E'_p\le E_p$, $E_p\ge E_\gamma\ge E'_\gamma$, and $E'_\gamma\ne E_p$, set
    $$
    \mu=\frac{E'_p-E_p}{E'_\gamma-E_p}.
    $$
    Let $\lambda_2(P)$ be the second largest eigenvalue counted with multiplicity. For a partial swap of rate $m=\mu^{\mathrm{PS}}\in(0,1]$ toward the same next Gibbs distribution, Proposition 2 gives $\lambda_2(P^{\mathrm{PS}})=1-m$. On the domain $1-\lambda_2(P)>0$, define $\tau_{\mathrm{rel}}(P)=1/(1-\lambda_2(P))$ and $\tau_{\mathrm{rel}}(P^{\mathrm{PS}})=1/m$.
    
    Does the implication
    $$
    \tau_{\mathrm{rel}}(P)\le \tau_{\mathrm{rel}}(P^{\mathrm{PS}})
    \quad\Longrightarrow\quad
    \mu\ge m
    $$
    hold at every such step of every run satisfying the assumptions below and for every such $m$?

## Source or original work

    Yutong Luo, Yi-Zheng Zhen, Xiangjing Liu, Daniel Ebler and Oscar Dahlsten, Bound on annealing performance from stochastic thermodynamics, with application to simulated annealing, arXiv:2311.10424v1 (2023). Journal DOI 10.1103/PhysRevE.108.054119. §IV.C, Eq. (50) and Proposition 2, p. 8. The dynamics are in §IV.A, Eqs. (30)–(32), p. 5. The partial swap and the energy hypotheses are in §IV.C, Eqs. (43)–(46) and Proposition 1, p. 7.

## Definitions and assumptions

    There are finitely many states, at least two, with real energies $E_i$. The neighbourhood relation is symmetric and has no loops, and every state $j$ has $d_j=|\mathcal N(j)|\ge 1$ neighbours. Adjacent states have equal degrees, which is the detailed-balance condition with respect to the Gibbs distribution for the proposal and acceptance rules in Eqs. (31)–(32).
    
    For inverse temperature $b$, set $\gamma_i(b)=e^{-bE_i}/\sum_\ell e^{-bE_\ell}$. For $i\ne j$ with $i\in\mathcal N(j)$, use
    $$
    P_{ij}(b)=\frac{\gamma_i(b)}{d_j(\gamma_i(b)+\gamma_j(b))}.
    $$
    Other off-diagonal entries are zero, and $P_{jj}(b)=1-\sum_{i\ne j}P_{ij}(b)$. The inverse-temperature schedule $(\beta_t)_{t\ge 0}$ is positive and strictly increasing. The probability vectors satisfy $p(0)=\gamma(\beta_0)$ and $p(t+1)=P(\beta_{t+1})p(t)$ for every $t\ge 0$. The mean energy of a vector $q$ is $\sum_i E_iq_i$. The characteristic polynomial of $P(\beta_{k+1})$ splits over $\mathbb R$, as it does under detailed balance.
