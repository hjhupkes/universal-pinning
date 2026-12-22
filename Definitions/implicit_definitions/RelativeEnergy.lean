import Pinning.PinningAudit
import Pinning.IncreasingFrontPersistence

set_option autoImplicit false
namespace Pinning.DefinitionChecks

open Filter Pinning.Lattice

/-
Manuscript, Section 5

Write $a=1/2+\alpha$ and $u=u^*+w$ with
$w\in\ell^2$. Denoting $(\Delta_\Z v)_i=v_{i+1}-2v_i+v_{i-1}$,
we can write \eqref{eq:stationary} as $\mathcal G(w;\alpha)=0$ in
$\ell^2$, where the map $\mathcal G:\ell^2\times\R\to\ell^2$ is given by
\begin{equation}\label{eq:analyticmap}
 \mathcal G(w;\alpha)=-d\Delta_\Z(u^*+w)+V'(u^*+w)
                 +\alpha(u^*+w)(1-u^*-w).
\end{equation}
Since $u^*$ solves \eqref{eq:stationary} with $a=1/2$, $\mathcal G(0;0)=0$. The map $\mathcal G$ is the gradient in $w$ of the relative energy
\begin{equation}\label{eq:relativeenergy}
 \renergy(w;\alpha)=\energy(u^*+w)-\energy(u^*)
 +\alpha\sum_{i\in\Z}\big[B(u_i^*+w_i)-B(u_i^*)\big],
 \qquad B(s)=\frac{s^2}{2}-\frac{s^3}{3}.
\end{equation}

Lean uses b = 1/2 + α for the full parameter a and u for the reference profile u*.
-/

theorem parameter_shift (s α : ℝ) :
    -potential (1/2 + α) s = balancedWell s + α * (s^2/2 - s^3/3) := by
  unfold potential balancedWell
  ring

/-- Lean expands the relative energy Υ(w; α) using the balanced energy
    and the sum of the differences of B weighted by α. -/
theorem relative_energy {d : ℝ} (hd : 0 < d) {u : ℤ → ℝ}
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hs : Summable (balancedActionTerm d u))
    (w : LatticeL2) (α : ℝ) :
    let B := fun s : ℝ => s^2/2 - s^3/3
    relativeAction d (1/2 + α) u w =
      action d (fun i => u i + w i) - action d u +
        α * ∑' i, (B (u i + w i) - B (u i)) := by
  intro B
  have hsum (b : ℝ) : Summable (relativeActionTerm d b u w) :=
    (relative_action_hasSum d b (relativeActionBackground hd u hu hs) w).summable
  unfold action
  rw [← balanced_relative_action_energy_difference hd.le hu hs w,
    ← sub_eq_iff_eq_add', ← tsum_mul_left]
  unfold relativeAction
  rw [← (hsum (1/2 + α)).tsum_sub (hsum (1/2))]
  apply tsum_congr
  intro i
  dsimp only [relativeActionTerm, potential, B]
  ring

/-- The gradient 𝒢(w; α) in (5.1) is the negative stationary residual. -/
theorem relative_gradient {d : ℝ} (hd : 0 < d) {u : ℤ → ℝ}
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hs : Summable (balancedActionTerm d u))
    (w : LatticeL2) (α : ℝ) (i : ℤ) :
    let v := fun j => u j + w j
    relativeActionGradient hd u hu hs w (1/2 + α) i =
      -d * (v (i+1) - 2*v i + v (i-1)) - f (1/2) (v i) + α * v i * (1-v i) := by
  intro v
  unfold relativeActionGradient
  rw [relative_gradient_apply]
  change -lineResidual (1/2 + α) d v i = _
  unfold lineResidual stationaryResidual f
  ring

#check_certificate Pinning.DefinitionChecks.parameter_shift
#check_certificate Pinning.DefinitionChecks.relative_energy
#check_certificate Pinning.DefinitionChecks.relative_gradient

end Pinning.DefinitionChecks
