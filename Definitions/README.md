# Definitions in the paper and in Lean

For a front on the integer lattice, the paper's limits (1.2) are

$$
\lim_{i\to-\infty}u_i=0,\qquad \lim_{i\to+\infty}u_i=1.
$$

In Lean these read `Tendsto u atBot (nhds 0)` and `Tendsto u atTop (nhds 1)`. The [result index](../Results/README.md) lists the checked theorems. This guide links the notation used in their statements and proofs to the corresponding Lean declarations. Some concepts appear as hypotheses, or are assembled from several declarations. The descriptions below explain how to read those cases.

The [definition checks](../Definitions.lean) are part of the default build. Run `lake build Definitions` to check them separately. Each file proves statements about the existing declarations in `Pinning/` and audits the proof dependencies with `#check_certificate`. The paper-to-Lean correspondence still requires mathematical review.

## Numbered definitions

### Definition 2.2 · Stationary isolation

[Lean checks for Definition 2.2](Definition_2_2_StationaryIsolation.lean)

Fix $(a,d)\in\Omega$. A front $u$ solving (2.1) is *isolated in $u+\ell^2$* if there is $r>0$ such that every $w\in\ell^2$ with $\|w\|_2<r$ for which $u+w$ solves (2.1) at the same parameter pair $(a,d)$ satisfies $w=0$.

The perturbed profile $u+w$ need not be monotone or take values in $[0,1]$.

- [`StationaryIsolated`](../Pinning/IncreasingFrontPersistence.lean#L31) is the predicate used in Propositions 2.3 and 2.4. It fixes $a=1/2$. Stationarity of $u$ is supplied separately by [`IncreasingFront`](../Pinning/IncreasingFrontPersistence.lean#L13).
- For general $a$, the conclusion of [`planar_isolation_gives_l2_stationary_isolation`](../Pinning/PlanarStationaryIsolation.lean#L59) spells out the implication for small perturbations. Its parameter is called `b`.

### Definition 3.2 · Sorted competitor

[Lean checks for Definition 3.2](Definition_3_2_SortedCompetitor.lean)

Let $v:\mathbb{Z}\to[0,1]$ and $N\in\mathbb{N}$. To form $\widehat v^{(N)}$, arrange the sequence

$$
0,\ v_{-N},\ldots,v_N,\ 1
$$

in non-decreasing order, keeping all repetitions. Place the sorted entries at consecutive lattice sites so that the first entry greater than or equal to $1/2$ lies at site $1$. Extend the sequence by zero to the left and by one to the right.

Lean treats the two endpoints separately. The following steps together describe the construction used in [Lemma 3.3](../Results/Lemma_3_3_EnergyBoundsForTheSortedCompetitor.lean).

1. Take the entries from $L=-N$ through $L+n=N$ by setting $n=2N$ in [`finite_balanced_segment_bound`](../Pinning/BalancedUnrestricted.lean#L86).
2. [`sorted_segment`](../Pinning/ConstrainedMinimum.lean#L34) produces a nondecreasing permutation of the interior list, preserving repetitions. [`pathSquaredJumps`](../Pinning/BalancedRearrangement.lean#L44) includes the edges to the fixed endpoints.
3. [`finiteBalancedProfile`](../Pinning/BalancedRearrangement.lean#L149) places the first interior entry at index zero and extends the list by zeros on the left and ones on the right. [`finite_balanced_profile_monotone`](../Pinning/BalancedRearrangement.lean#L246) and [`finite_balanced_profile_end_states`](../Pinning/BalancedRearrangement.lean#L235) give its order and limits.
4. For this profile $u$, [`balanced_connection_crossing`](../Pinning/BalancedAction.lean#L155) gives $j$ with $u_j<1/2\le u_{j+1}$. The translate $i\mapsto u_{i+j}$ puts the **first** entry at least $1/2$ at site 1, even when several entries equal $1/2$. [`balanced_action_integer_translate`](../Pinning/BalancedAction.lean#L146) proves energy invariance.

[`sorted_competitor_placement`](../Pinning/ConstrainedMinimum.lean#L65) combines the two sorting estimates with the exact placement rule and the two limits. The proof can compare energies before translating, since [`ordered_balanced_minimum_without_anchor`](../Pinning/BalancedAction.lean#L175) already removes the crossing constraint. There is no separate Lean function named $\widehat v^{(N)}$.

## Other definitions and notation

The [unnumbered definitions](implicit_definitions/) are grouped by topic. The last column links to the checks of the formulas and hypotheses in each row.

### Sections 1–2 · Fronts and energy

| Paper | Lean correspondence | Lean checks |
| --- | --- | --- |
| Parameters $\Omega$ and balance | Theorems take $d>0$ as a hypothesis. [`pinningSet`](../Pinning/IncreasingFrontPersistence.lean#L18) imposes $0\le a\le1$. Balance is the literal `1/2`. | [Range](implicit_definitions/FrontsAndPinning.lean#L49) |
| Reaction $g(u;a)$, stationary equation | [`f`](../Pinning/NagumoEquation.lean#L17) takes the parameter first. [`stationaryResidual`](../Pinning/NagumoEquation.lean#L25) uses three site values. [`lineResidual`](../Pinning/NagumoEquation.lean#L72) evaluates it on a profile at an integer site. The equation sets this residual to zero. | [Cubic](implicit_definitions/FrontsAndPinning.lean#L39) · [Equation](implicit_definitions/FrontsAndPinning.lean#L41) |
| Stationary front, $\mathcal P(d)$ | [`pinningSet`](../Pinning/IncreasingFrontPersistence.lean#L18) requires a stationary, nondecreasing profile in $[0,1]$ with limits (1.2). [`IncreasingFront`](../Pinning/IncreasingFrontPersistence.lean#L13) requires strict increase and values in $(0,1)$. | [Set](implicit_definitions/FrontsAndPinning.lean#L49) · [Strict](implicit_definitions/FrontsAndPinning.lean#L58) |
| Edges $a^-(d),a^+(d)$ | [`strict_pinning_edges_of_interval`](../Pinning/IncreasingFrontPersistence.lean#L97) uses `sInf` and `sSup`. The strict edge inequalities require no proof that either extremum is attained. | [Edges](implicit_definitions/FrontsAndPinning.lean#L66) |
| $V$ and $\mathcal{E}$ | [`balancedWell`](../Pinning/BalancedAction.lean#L13) is $V$. [`balancedActionTerm`](../Pinning/BalancedAction.lean#L15) is the summand. [`balancedAction`](../Pinning/BalancedAction.lean#L18) takes values in $[0,\infty]$. [`action`](../Pinning/IncreasingFrontPersistence.lean#L24) is the real sum used with a summability hypothesis. [`balanced_action_toReal`](../Pinning/BalancedAction.lean#L38) relates them for $d\ge0$. | [Well](implicit_definitions/BalancedEnergy.lean#L39) · [Term](implicit_definitions/BalancedEnergy.lean#L47) · [Sum](implicit_definitions/BalancedEnergy.lean#L50) |
| Admissible class $\mathcal{A}$, minimizing front | The competitor hypotheses in [`IsActionMinimizer`](../Pinning/IncreasingFrontPersistence.lean#L26) are the two limits and `Summable (balancedActionTerm d v)`. The predicate includes finite energy of the minimizer. [`exists_increasing_action_minimizer`](../Pinning/IncreasingFrontPersistence.lean#L36) supplies its limits via [`IncreasingFront`](../Pinning/IncreasingFrontPersistence.lean#L13). | [Finiteness](implicit_definitions/BalancedEnergy.lean#L55) · [Minimum](implicit_definitions/BalancedEnergy.lean#L65) |
| Single-site variation | [`coordinateEnergy`](../Pinning/NagumoEquation.lean#L75) records the terms affected by changing one site. [`balanced_coordinate_energy_difference`](../Pinning/BalancedRearrangement.lean#L10) computes the change and [`balanced_minimum_stationary`](../Pinning/BalancedStationaryFront.lean#L8) takes the derivative. | [Variation](implicit_definitions/BalancedEnergy.lean#L79) |

### Section 3 · Existence of a minimizing front

| Paper | Lean correspondence | Lean checks |
| --- | --- | --- |
| $\mathcal{M}$ | [`OrderedBalancedCrossing`](../Pinning/BalancedAction.lean#L21) imposes range, nondecreasing order and $u_0\le1/2\le u_1$. Add summability for membership in $\mathcal{M}$. [`finite_ordered_balanced_action_end_states`](../Pinning/BalancedAction.lean#L108) then gives both limits. | [Order](implicit_definitions/Minimization.lean#L41) · [Limits](implicit_definitions/Minimization.lean#L53) |
| Heaviside step sequence | [`balancedStep`](../Pinning/BalancedAction.lean#L24) is zero through site 0 and one from site 1 onward. | [Step](implicit_definitions/Minimization.lean#L65) |
| Infimum $m$ and minimizing sequence | In [`normalized_minimizing_subsequence`](../Pinning/ConstrainedMinimum.lean#L10), `lower` bounds all finite-energy competitors from below by $m$. The energies of the ordered sequence converge to this finite value by `hseq`. The lemma permits the larger closed crossing class for the sequence. | [Infimum](implicit_definitions/Minimization.lean#L72) |
| Coordinatewise projection $\tilde v$ onto $[0,1]$ and finite energy | [`balancedClamp`](../Pinning/BalancedUnrestricted.lean#L8) clips each value. [`finiteBalancedAction`](../Pinning/BalancedRearrangement.lean#L134) combines the jump cost with the sum of the interior wells. | [Clamp](implicit_definitions/Minimization.lean#L86) · [Path](implicit_definitions/Minimization.lean#L88) |

### Section 4 · Invariant manifolds and stationary isolation

| Paper | Lean correspondence | Lean checks |
| --- | --- | --- |
| $h=d^{-1/2}$, $p_i=(u_{i-1},u_i)$, $F,F^{-1}$ | [`stationary_spatial_mesh_encoding`](../Pinning/SpatialDynamics.lean#L93) uses $h^2d=1$. [`complexSequencePair`](../Pinning/BalancedFrontTailCapture.lean#L143) at index $j$ is $p_{j+1}$. [`spatialMap`](../Pinning/SpatialDynamics.lean#L51) and [`spatialInverse`](../Pinning/SpatialDynamics.lean#L54) use the complex cubic [`complexCubic`](../Pinning/SpatialDynamics.lean#L39). | [Mesh](implicit_definitions/SpatialDynamics.lean#L43) · [Pair](implicit_definitions/SpatialDynamics.lean#L48) · [Maps](implicit_definitions/SpatialDynamics.lean#L52) · [Orbit](implicit_definitions/SpatialDynamics.lean#L57) |
| $\delta,\rho$ and $S,T$ | [`characteristicExponent`](../Pinning/SpatialDynamics.lean#L12) and [`balancedRho`](../Pinning/BalancedEntireSeparatrices.lean#L15) give $\delta$ and $e^{-\delta}$. [`stableOne`](../Pinning/BalancedEntireSeparatrices.lean#L17) parametrizes the stable curve at $(1,1)$ and [`unstableZero`](../Pinning/BalancedEntireSeparatrices.lean#L20) the unstable curve at $(0,0)$. | [Parameters](implicit_definitions/SpatialDynamics.lean#L64) · [Curves](implicit_definitions/SpatialDynamics.lean#L70) · [Scaling](implicit_definitions/SpatialDynamics.lean#L75) |
| $Q$, $q_k$, $\beta_k$, coefficients of powers | [`canonicalQ`](../Pinning/BalancedEntireSeparatrices.lean#L13) uses [`generating`](../Pinning/EntireGeneratingFunction.lean#L174) with [`coefficients`](../Pinning/SeriesCoefficients.lean#L237). For $k\ge1$ the sign $(-1)^{k-1}$ is inserted by the series. [`multiplier`](../Pinning/SeriesCoefficients.lean#L15) is $1/\beta_k$ for $k\ge2$. [`pair`](../Pinning/SeriesCoefficients.lean#L95) and [`triple`](../Pinning/SeriesCoefficients.lean#L98) give the convolutions in [`IsCoefficientSequence`](../Pinning/SeriesCoefficients.lean#L102). | [Series](implicit_definitions/PowerSeries.lean#L34) · [Powers](implicit_definitions/PowerSeries.lean#L39) · [Recursion](implicit_definitions/PowerSeries.lean#L44) |
| Local coincidence, overlap $U$, transition $\theta$ | [`curveGermCoincidence`](../Pinning/ReciprocalTransition.lean#L164) expresses local analytic reparametrization. [`curveOverlapDomain`](../Pinning/ReciprocalTransition.lean#L200) and [`curveOverlapTransition`](../Pinning/ReciprocalTransition.lean#L203) define $U$ and $\theta$. [`reciprocalExtension`](../Pinning/ReciprocalTransition.lean#L21) extends $1/\theta$ by zero to give $J$. | [Local](implicit_definitions/CurveIntersections.lean#L41) · [Overlap](implicit_definitions/CurveIntersections.lean#L48) · [Reciprocal](implicit_definitions/CurveIntersections.lean#L62) |
| Local inverse $\psi$ and the two tails | [`canonical_real_tail_chart`](../Pinning/BalancedTailIdentification.lean#L242) supplies the local parameter. [`balanced_entire_two_tail_capture`](../Pinning/BalancedFrontTailCapture.lean#L72) uses $u_{L-i}$ and $1-u_{R+i}$ for $i\ge0$. Both tend to zero because the original front tends to zero on the left and one on the right. | [Inverse](implicit_definitions/CurveIntersections.lean#L68) · [Limits](implicit_definitions/CurveIntersections.lean#L83) |
| Local intersection parameters $s=\psi(1-u_R)$ and $t=\rho^{-M}\psi(u_L)$, $M=R-L+1$ | [`HasStationaryCurveCapture`](../Pinning/StationaryCurveIsolation.lean#L14) requires continuous choices of both curve parameters at the reference front for a fixed pair of sites. | [Capture](implicit_definitions/CurveIntersections.lean#L91) |

### Section 5 · Persistence of the minimum

| Paper | Lean correspondence | Lean checks |
| --- | --- | --- |
| $\ell^2(\mathbb Z)$, $\Delta_{\mathbb Z}$ | [`LatticeL2`](../Pinning/BalancedHessian.lean#L108) is the real sequence space. [`latticeShift`](../Pinning/BalancedHessian.lean#L130) gives translations and [`latticeDifference`](../Pinning/RelativeAction.lean#L82) the forward difference. The Hessian combines shifts to form $-d\Delta_{\mathbb Z}$. | [Norm](implicit_definitions/Hessian.lean#L33) · [Shifts](implicit_definitions/Hessian.lean#L36) |
| $\alpha$, $B$, relative energy $\Upsilon(w;\alpha)$ | [`relativeAction`](../Pinning/RelativeAction.lean#L105) uses $b=1/2+\alpha$. [`relativeActionTerm`](../Pinning/RelativeAction.lean#L101) incorporates $B$ through $-\mathrm{potential}(b,s)=V(s)+(b-1/2)B(s)$, with [`potential`](../Pinning/NagumoEquation.lean#L21) the primitive of the reaction. | [Shift](implicit_definitions/RelativeEnergy.lean#L30) · [Energy](implicit_definitions/RelativeEnergy.lean#L37) |
| Gradient $\mathcal G(w;\alpha)$ | [`relativeActionGradient`](../Pinning/RelativeGradient.lean#L217) uses the reference profile. [`relative_gradient_apply`](../Pinning/RelativeGradient.lean#L23) gives the negative stationary residual at each site. | [Gradient](implicit_definitions/RelativeEnergy.lean#L58) |
| Hessian $H$, comparison operator $H_0$, Wronskian $W_i$ | [`balancedHessianOperator`](../Pinning/BalancedHessian.lean#L162) applies to profiles in $[0,1]$. [`hessian_for_end_limits`](../Pinning/HessianAtEndLimits.lean#L32) handles the general end limits. [`balancedBaseOperator`](../Pinning/BalancedFredholm.lean#L93) gives $H_0$ and [`latticeWronskian`](../Pinning/LatticeWronskian.lean#L10) gives $W_i$. | [Hessian](implicit_definitions/Hessian.lean#L40) · [Limits](implicit_definitions/Hessian.lean#L50) · [Base](implicit_definitions/Hessian.lean#L60) · [Wronskian](implicit_definitions/Hessian.lean#L65) |
| Kernel $K$, unit vector $\phi$, projection $P$ | [`balanced_projected_analytic_reduction`](../Pinning/LyapunovSchmidtReduction.lean#L11) uses the kernel and orthogonal projection onto its orthogonal complement. [`nonzero_hessian_kernel_unit`](../Pinning/LyapunovSchmidtReduction.lean#L143) supplies the unit vector. | [Projection](implicit_definitions/LyapunovSchmidt.lean#L31) · [Range](implicit_definitions/LyapunovSchmidt.lean#L46) |
| $y(s;\alpha)$, $w(s;\alpha)=s\phi+y(s;\alpha)$, $e(s;\alpha)$, $G(s;\alpha)$ | [`balanced_scalar_analytic_reduction`](../Pinning/LyapunovSchmidtReduction.lean#L166) gives the analytic correction. [`reducedProfile`](../Pinning/LyapunovSchmidtReduction.lean#L208) and [`scalarRelativeAction`](../Pinning/LyapunovSchmidtReduction.lean#L211) give $w$ and $e$. [`reduced_relative_action_derivative`](../Pinning/LyapunovSchmidtReduction.lean#L94) expresses the scalar derivative $G$ using the gradient. | [Profile](implicit_definitions/LyapunovSchmidt.lean#L62) · [Derivative](implicit_definitions/LyapunovSchmidt.lean#L70) |

### Appendix A and scope

The [checks for separatrices](implicit_definitions/Separatrices.lean) cover the spatial map and its inverse, the two fixed points and characteristic roots, convergence under iteration and the exclusion of local analytic overlap for these curves.

The proof concerns stationary solutions. The time evolution, traveling speeds and continuum comparison in the introduction provide context. Appendix A uses holomorphic automorphisms, hyperbolic saddles, separatrices and common analytic arcs in an alternative proof. [`spatial_map_biholomorphic`](../Pinning/SpatialDynamics.lean#L57) and [`balanced_characteristic_roots`](../Pinning/SpatialDynamics.lean#L113) cover properties of the specific map. The general theorem of Ushiki is external to the Lean proof.
