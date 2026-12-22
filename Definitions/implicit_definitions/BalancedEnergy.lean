import Pinning.PinningAudit
import Pinning.IncreasingFrontPersistence

set_option autoImplicit false
namespace Pinning.DefinitionChecks

open Filter Pinning.Lattice

/-
Manuscript, Section 2

\begin{equation}\label{eq:energy}
 \energy(u)=\sum_{i\in\Z}
 \left[\frac d2(u_{i+1}-u_i)^2+V(u_i)\right],\qquad
 V(s)=\frac14s^2(1-s)^2,\qquad V'(s)=-g(s;1/2).
\end{equation}

For a sequence $u$ with finite energy $\energy(u)<\infty$ and a finitely supported perturbation
$\eta:\Z\to\R$, the first variation is
\begin{equation}\label{eq:first-variation}
 \left.\frac{d}{dt}\energy(u+t\eta)\right|_{t=0}
 =\sum_{i\in\Z}
 \big[d(2u_i-u_{i-1}-u_{i+1})-g(u_i;1/2)\big]\eta_i.
\end{equation}
At an energy minimum this vanishes for every such $\eta$. Taking
$\eta=e^{(i)}$ at each site $i$, we recover \eqref{eq:stationary}
at $a=1/2$.

The admissible class for the minimization is
\[
 \mathcal{A}=\left\{u:\Z\to\R:
 \lim_{i\to-\infty}u_i=0,\quad
 \lim_{i\to+\infty}u_i=1,\quad \energy(u)<\infty\right\}.
\]
We call $u\in\mathcal{A}$ a \emph{minimizing front} if
$\energy(u)\leq\energy(v)$ for every $v\in\mathcal{A}$. Note that sequences $v\in\mathcal{A}$ need not be stationary or monotone, or even take values in $[0,1]$.
-/

theorem balanced_well (s : ℝ) :
    balancedWell s = s^2 * (1-s)^2 / 4 ∧
    HasDerivAt balancedWell (-f (1/2) s) s := by
  refine ⟨rfl, ?_⟩
  rw [show balancedWell = fun t => -potential (1/2) t from
    funext balanced_well_potential_identity]
  exact (derivative_potential (1/2) s).neg

theorem energy_summand (d : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    balancedActionTerm d u i = d/2 * (u (i+1) - u i)^2 + balancedWell (u i) := rfl

theorem energy_sum {d : ℝ} (hd : 0 < d) (u : ℤ → ℝ) :
    balancedAction d u = ∑' i, ENNReal.ofReal (balancedActionTerm d u i) ∧
    (balancedAction d u).toReal = action d u :=
  ⟨rfl, balanced_action_toReal hd.le u⟩

theorem finite_energy {d : ℝ} (hd : 0 < d) (u : ℤ → ℝ) :
    balancedAction d u ≠ ⊤ ↔ Summable (balancedActionTerm d u) := by
  constructor
  · intro h
    simpa only [ENNReal.toReal_ofReal (balanced_action_term_nonneg hd.le u _)]
      using ENNReal.summable_toReal h
  · exact fun h => h.tsum_ofReal_ne_top

/-- Lean combines the end limits with IsActionMinimizer to express
    minimization over the admissible class 𝒜. -/
theorem minimizing_front {d : ℝ} (hd : 0 < d) (u : ℤ → ℝ) :
    let A := {v : ℤ → ℝ | Tendsto v atBot (nhds 0) ∧ Tendsto v atTop (nhds 1) ∧
      balancedAction d v ≠ ⊤}
    (Tendsto u atBot (nhds 0) ∧ Tendsto u atTop (nhds 1) ∧ IsActionMinimizer d u) ↔
      u ∈ A ∧ ∀ v ∈ A, action d u ≤ action d v := by
  intro A
  constructor
  · rintro ⟨hl, hr, hs, hm⟩
    exact ⟨⟨hl, hr, (finite_energy hd u).mpr hs⟩,
      fun v hv => hm v hv.1 hv.2.1 ((finite_energy hd v).mp hv.2.2)⟩
  · rintro ⟨⟨hl, hr, hs⟩, hm⟩
    exact ⟨hl, hr, (finite_energy hd u).mp hs,
      fun v hvl hvr hv => hm v ⟨hvl, hvr, (finite_energy hd v).mpr hv⟩⟩

theorem single_site_variation (d : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    HasDerivAt (coordinateEnergy (1/2) d (u (i-1)) (u (i+1)))
      (-lineResidual (1/2) d u i) (u i) :=
  coordinateEnergy_derivative _ _ _ _ _

#check_certificate Pinning.DefinitionChecks.balanced_well
#check_certificate Pinning.DefinitionChecks.energy_summand
#check_certificate Pinning.DefinitionChecks.energy_sum
#check_certificate Pinning.DefinitionChecks.finite_energy
#check_certificate Pinning.DefinitionChecks.minimizing_front
#check_certificate Pinning.DefinitionChecks.single_site_variation

end Pinning.DefinitionChecks
