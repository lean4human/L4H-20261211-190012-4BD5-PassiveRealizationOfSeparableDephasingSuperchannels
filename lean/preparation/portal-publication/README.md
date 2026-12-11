# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Passive realization of separable dephasing superchannels

## Original statement

    For every integer $d\ge 3$, let $C$ be the Gram matrix of a dephasing superchannel on $d$-dimensional quantum channels. Suppose that $C/d^2$ is separable across the output and input factors and that the diagonal entries within each off-diagonal block of $C$ are equal. Must there exist a finite-dimensional passive-memory realization of this superchannel?

## Source or original work

    Roberto Salazar and Fereshte Shahbeigi, “Dephasing Noise Simulation for Coherence-Generating Devices,” first arXiv version, 28 March 2024. Section Five, subsection C, printed and PDF page seven, left column. In the first paragraph after the proof of Proposition One, see the sentences from “Furthermore, in the qubit case”.

## Definitions and assumptions

    All matrices are complex. A density matrix is positive semidefinite with trace one. The Gram matrix $C$ is positive semidefinite with unit diagonal. Its row and column indices are pairs consisting of an output index followed by an input index. All diagonal blocks coincide. For any system indices $i,k,j,l$, the diagonal block condition and the hypothesis on off-diagonal blocks are, respectively,
    
    $$C_{(i,j),(i,l)}=C_{(k,j),(k,l)},\qquad i\ne k\ \Longrightarrow\ C_{(i,j),(k,j)}=C_{(i,l),(k,l)}.$$
    
    Separability of $C/d^2$ means that there are finitely many pairs of output and input density matrices $P_a,Q_a$ with real weights $q_a$ satisfying
    
    $$\frac{C}{d^2}=\sum_a q_a P_a\otimes Q_a,\qquad q_a\ge 0,\qquad \sum_a q_a=1.$$
    
    Write $S$ for the $d$-dimensional system. A realization can choose any positive finite dimensions for the initial memory $M_{\mathrm{in}}$, the intermediate memory $M$, and the final memory $M_{\mathrm{out}}$. It uses a density matrix $\tau$ on $M_{\mathrm{in}}$, an encoding channel $N_{\mathrm{en}}$ from $S\otimes M_{\mathrm{in}}$ to $S\otimes M$, and a decoding channel $N_{\mathrm{de}}$ from $S\otimes M$ to $S\otimes M_{\mathrm{out}}$. Channels are completely positive and trace preserving. Equivalently, they have a finite Kraus family $(K_a)_a$ with $\sum_a K_a^\dagger K_a=I$ on the input space.
    
    For every system channel $E$, the resulting map and the required Schur product identity are
    
    $$\Xi[E](X)=\operatorname{Tr}_{M_{\mathrm{out}}}\!\left[N_{\mathrm{de}}\!\left((E\otimes\mathrm{id}_M)\!\left(N_{\mathrm{en}}(X\otimes\tau)\right)\right)\right],\qquad J(\Xi[E])=C\odot J(E).$$
    
    Here $\odot$ is the entrywise product. In the preferred basis, the normalized Choi matrix is
    
    $$J(E)_{(i,j),(k,l)}=d^{-1}[E(|j\rangle\langle l|)]_{ik}.$$
    
    Passivity requires the intermediate memory marginal to be independent of the system input. For every pair of system density matrices $\rho,\sigma$,
    
    $$\operatorname{Tr}_S N_{\mathrm{en}}(\rho\otimes\tau)=\operatorname{Tr}_S N_{\mathrm{en}}(\sigma\otimes\tau).$$
