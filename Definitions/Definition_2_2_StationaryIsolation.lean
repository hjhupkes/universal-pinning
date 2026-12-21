import Pinning.PinningAudit
import Pinning.IncreasingFrontPersistence

set_option autoImplicit false
namespace Pinning.DefinitionChecks

open Filter Pinning.Lattice

/-- Definition 2.2 at balance. Stationarity of the reference profile is a
    separate hypothesis in the paper. No order assumption is made on u+w. -/
theorem stationary_isolation (d : ℝ) (u : ℤ → ℝ) :
    StationaryIsolated d u ↔
      ∃ r : ℝ, 0 < r ∧ ∀ w : LatticeL2, ‖w‖ < r →
        (∀ i, lineResidual (1/2) d (fun j => u j + w j) i = 0) → w = 0 :=
  Iff.rfl

/-- At arbitrary a, the planar isolation criterion gives the same implication
    for perturbations at the unchanged parameter pair (a,d). -/
theorem stationary_isolation_at_parameter {a d : ℝ} (hd : 0 < d)
    {u : ℤ → ℝ} (hu : ∀ i, lineResidual a d u i = 0) (j : ℤ)
    (S : Set (ℝ × ℝ)) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hcover : ∀ w : LatticeL2, ‖w‖ < ρ →
      (∀ i, lineResidual a d (fun k => u k + w k) i = 0) →
      (u j + w j, u (j+1) + w (j+1)) ∈ S)
    (hisol : ∀ p ∈ S, dist p (u j, u (j+1)) < r → p = (u j, u (j+1))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : LatticeL2, ‖w‖ < ε →
      (∀ i, lineResidual a d (fun k => u k + w k) i = 0) → w = 0 :=
  ⟨min ρ r, planar_isolation_gives_l2_stationary_isolation hd.ne' hu j S hρ hr hcover hisol⟩

#check_certificate Pinning.DefinitionChecks.stationary_isolation
#check_certificate Pinning.DefinitionChecks.stationary_isolation_at_parameter

end Pinning.DefinitionChecks
