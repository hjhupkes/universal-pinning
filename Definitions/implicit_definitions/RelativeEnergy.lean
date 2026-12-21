import Pinning.PinningAudit
import Pinning.IncreasingFrontPersistence

set_option autoImplicit false
namespace Pinning.DefinitionChecks

open Filter Pinning.Lattice

/- Section 5. Lean uses the full parameter b = 1/2 + α.
   The paper's primitive B is written out in the checks below. -/

theorem parameter_shift (s α : ℝ) :
    -potential (1/2 + α) s = balancedWell s + α * (s^2/2 - s^3/3) := by
  unfold potential balancedWell
  ring

/-- The infinite relative action agrees with the difference of balanced
    energies plus the variation of B, for every square-summable perturbation. -/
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

/-- The sign convention for the gradient and the stationary equation. -/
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
