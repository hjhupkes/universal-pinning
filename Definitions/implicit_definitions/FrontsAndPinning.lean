import Pinning.PinningAudit
import Pinning.IncreasingFrontPersistence

set_option autoImplicit false
namespace Pinning.DefinitionChecks

open Filter Pinning.Lattice

/-
Manuscript, Section 1

We consider the spatially discrete Nagumo equation
\begin{equation}\label{eq:lattice}
 \dot u_i=d(u_{i+1}-2u_i+u_{i-1})+g(u_i;a),\qquad i\in\Z,\quad t>0,
\end{equation}
with the cubic nonlinearity $g(s;a)=s(1-s)(s-a)$ and parameters $(a,d)\in\Omega$, where $\Omega=[0,1]\times(0,\infty)$ is the parameter half-strip. We consider stationary fronts $u:\Z\to[0,1]$ of \eqref{eq:lattice} connecting the constant states zero and one, with limits
\begin{equation}\label{eq:int:limits}
 \lim_{i\to-\infty}u_i=0,\qquad
 \lim_{i\to+\infty}u_i=1.
\end{equation}
For each $d>0$, we define the pinning set
\begin{equation}\label{eq:pinset}
 \mathcal P(d)=\{a\in[0,1]:\text{there exists a non-decreasing stationary front}\}.
\end{equation}

\[
 \mathcal P(d)=[a^-(d),a^+(d)]\subset(0,1),\qquad
 a^-(d)=\min\mathcal P(d),\quad a^+(d)=\max\mathcal P(d).
\]

Manuscript, Section 2

The stationary equation associated with \eqref{eq:lattice} is
\begin{equation}\label{eq:stationary}
 d(u_{i+1}-2u_i+u_{i-1})+g(u_i;a)=0,\qquad i\in\Z.
\end{equation}
-/

theorem cubic_reaction (a s : ℝ) : f a s = s * (1-s) * (s-a) := rfl

theorem stationary_equation (a d : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    lineResidual a d u i =
      d * (u (i+1) - 2*u i + u (i-1)) + u i * (1-u i) * (u i-a) := by
  unfold lineResidual stationaryResidual f
  ring

/-- Lean spells out the non-decreasing stationary front in (1.3), including
    the range [0,1] and both limits in (1.2). -/
theorem pinning_set (a d : ℝ) :
    (0 < d ∧ a ∈ pinningSet d) ↔
      (a,d) ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Ioi (0:ℝ) ∧
      ∃ u : ℤ → ℝ, (∀ i, u i ∈ Set.Icc (0:ℝ) 1) ∧ Monotone u ∧
        (∀ i, lineResidual a d u i = 0) ∧
        Tendsto u atBot (nhds 0) ∧ Tendsto u atTop (nhds 1) := by
  simp only [pinningSet, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, Set.mem_Ioi]
  tauto

theorem increasing_front (a d : ℝ) (u : ℤ → ℝ) :
    IncreasingFront a d u ↔
      (∀ i, 0 < u i ∧ u i < 1) ∧ StrictMono u ∧
      (∀ i, lineResidual a d u i = 0) ∧
      Tendsto u atBot (nhds 0) ∧ Tendsto u atTop (nhds 1) := Iff.rfl

/-- When the extrema are attained, sInf and sSup give the minimum and maximum
    defining the endpoints of the pinning set. -/
theorem pinning_edges {d l r : ℝ}
    (hl : IsLeast (pinningSet d) l) (hr : IsGreatest (pinningSet d) r) :
    sInf (pinningSet d) = l ∧ sSup (pinningSet d) = r :=
  ⟨hl.csInf_eq, hr.csSup_eq⟩

#check_certificate Pinning.DefinitionChecks.cubic_reaction
#check_certificate Pinning.DefinitionChecks.stationary_equation
#check_certificate Pinning.DefinitionChecks.pinning_set
#check_certificate Pinning.DefinitionChecks.increasing_front
#check_certificate Pinning.DefinitionChecks.pinning_edges

end Pinning.DefinitionChecks
