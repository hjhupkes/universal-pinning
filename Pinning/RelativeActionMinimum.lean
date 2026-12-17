import Pinning.RelativeActionCalculus

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem balanced_relative_action_energy_difference {d : ℝ} (hd : 0 ≤ d)
    {s : ℤ → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hsum : Summable (balancedActionTerm d s)) (v : LatticeL2) :
    relativeAction d (1/2) s v=
      (∑' k, balancedActionTerm d (fun j => s j+v j) k)-
      ∑' k, balancedActionTerm d s k := by
  have hp := balanced_l2_perturbation_summable hd hs hsum (lp.memℓp v)
  rw [← hp.tsum_sub hsum]
  apply tsum_congr
  intro k
  dsimp only [relativeActionTerm,balancedActionTerm]
  rw [balanced_well_potential_identity,balanced_well_potential_identity]
  ring

/-- Transfer of the certified affine action minimum to the actual
    renormalized infinite action, with no formal replacement functional. -/
theorem balanced_relative_action_minimum {d : ℝ} (hd : 0 ≤ d)
    {s : ℤ → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hsum : Summable (balancedActionTerm d s))
    (hmin : ∀ v : LatticeL2, (∑' k, balancedActionTerm d s k) ≤
      ∑' k, balancedActionTerm d (fun j => s j+v j) k) :
    relativeAction d (1/2) s 0=0 ∧ ∀ v : LatticeL2, 0 ≤ relativeAction d (1/2) s v := by
  have hz : (fun j => s j+(0:LatticeL2) j)=s := by
    funext j
    change s j+0=s j
    exact add_zero _
  constructor
  · rw [balanced_relative_action_energy_difference hd hs hsum 0,hz,sub_self]
  · intro v
    rw [balanced_relative_action_energy_difference hd hs hsum v]
    exact sub_nonneg.mpr (hmin v)

end
end Pinning.Lattice
