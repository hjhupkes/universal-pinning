import Pinning.AnalyticDirichletTail
import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def positiveRestriction (v : LatticeL2) : positiveLattice := by
  let c : ℤ → ℝ := fun k => if 0 < k then 1 else 0
  let T := latticeDiagonal c (by norm_num : (0:ℝ)≤1) (by intro k; dsimp [c]; split <;> norm_num)
  refine ⟨T v,fun k hk => ?_⟩
  change c k*v k=0
  simp [c,show ¬ 0 < k by omega]

theorem positive_restriction_apply (v : LatticeL2) (k : ℤ) :
    (positiveRestriction v:LatticeL2) k=if 0 < k then v k else 0 := by
  change (if 0 < k then (1:ℝ) else 0)*v k= _
  split <;> simp_all

theorem positive_restriction_norm (v : LatticeL2) : ‖positiveRestriction v‖ ≤ ‖v‖ := by
  have hb : ∀ k : ℤ, ‖(positiveRestriction v:LatticeL2) k‖ ≤ ‖v k‖ := by
    intro k
    rw [positive_restriction_apply]
    split <;> simp
  exact lp.norm_mono (by norm_num : (2:ENNReal) ≠ 0) hb

def rawRightTail (s : ℤ → ℝ) (N : ℤ) (k : ℤ) : ℝ := if N < k then s k else 0

theorem raw_right_tail_square_bound {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) {N0 : ℤ}
    (hhalf : ∀ k, N0 < k → s k ≤ 1/2) (n : ℕ) (k : ℤ) :
    (rawRightTail s (N0+(n:ℤ)) k)^2 ≤ 16*balancedWell (s k) := by
  unfold rawRightTail
  split_ifs with hk
  · have h := balanced_well_lower_half (hs k).1 (hhalf k (by omega))
    linarith
  · simpa only [zero_pow (by norm_num : (2:ℕ)≠0)] using
      mul_nonneg (by norm_num : (0:ℝ)≤16) (balanced_well_nonneg (s k))

theorem raw_right_tail_mem {s : ℤ → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hwell : Summable (fun k => balancedWell (s k))) {N0 : ℤ}
    (hhalf : ∀ k, N0 < k → s k ≤ 1/2) (n : ℕ) :
    Memℓp (rawRightTail s (N0+(n:ℤ))) 2 := by
  have ht : Summable (fun k => (rawRightTail s (N0+(n:ℤ)) k)^2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (raw_right_tail_square_bound hs hhalf n) (hwell.mul_left 16)
  apply memℓp_gen
  simpa [Real.norm_eq_abs,Real.rpow_two,ENNReal.toReal_ofNat] using ht

def finiteEnergyRightTail {s : ℤ → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hwell : Summable (fun k => balancedWell (s k))) {N0 : ℤ}
    (hhalf : ∀ k, N0 < k → s k ≤ 1/2) (n : ℕ) : LatticeL2 :=
  ⟨rawRightTail s (N0+(n:ℤ)),raw_right_tail_mem hs hwell hhalf n⟩

theorem finite_energy_right_tail_norm_zero {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hwell : Summable (fun k => balancedWell (s k))) {N0 : ℤ}
    (hhalf : ∀ k, N0 < k → s k ≤ 1/2) :
    Filter.Tendsto (fun n => ‖finiteEnergyRightTail hs hwell hhalf n‖)
      Filter.atTop (nhds 0) := by
  have hpoint : ∀ k : ℤ, Filter.Tendsto
      (fun n : ℕ => (rawRightTail s (N0+(n:ℤ)) k)^2) Filter.atTop (nhds 0) := by
    intro k
    apply tendsto_const_nhds.congr'
    refine Filter.eventually_atTop.mpr ⟨(k-N0).toNat,fun n hn => ?_⟩
    simp [rawRightTail,show ¬ N0+(n:ℤ) < k by omega]
  have ht := tendsto_tsum_of_dominated_convergence (hwell.mul_left 16) hpoint
    (Filter.Eventually.of_forall (fun n k => by
      simpa only [Real.norm_eq_abs,abs_sq] using
        raw_right_tail_square_bound hs hhalf n k))
  have hsq : Filter.Tendsto (fun n => ‖finiteEnergyRightTail hs hwell hhalf n‖^2)
      Filter.atTop (nhds 0) := by
    simpa only [lattice_l2_norm_sq,finiteEnergyRightTail,tsum_zero] using ht
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq

def positiveEnergyTail {s : ℤ → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hwell : Summable (fun k => balancedWell (s k))) {N0 : ℤ}
    (hhalf : ∀ k, N0 < k → s k ≤ 1/2) (n : ℕ) : positiveLattice :=
  positiveRestriction (latticeShift (N0+(n:ℤ)) (finiteEnergyRightTail hs hwell hhalf n))

theorem positive_energy_tail_apply {s : ℤ → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hwell : Summable (fun k => balancedWell (s k))) {N0 : ℤ}
    (hhalf : ∀ k, N0 < k → s k ≤ 1/2) (n : ℕ) (k : ℤ) :
    (positiveEnergyTail hs hwell hhalf n:LatticeL2) k=
      if 0 < k then s (k+(N0+(n:ℤ))) else 0 := by
  rw [positiveEnergyTail,positive_restriction_apply]
  split_ifs with hk
  · rw [lattice_shift_apply]
    change rawRightTail s (N0+(n:ℤ)) (k+(N0+(n:ℤ)))= _
    simp [rawRightTail,show N0+(n:ℤ) < k+(N0+(n:ℤ)) by omega]
  · rfl

theorem positive_energy_tail_norm_zero {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hwell : Summable (fun k => balancedWell (s k))) {N0 : ℤ}
    (hhalf : ∀ k, N0 < k → s k ≤ 1/2) :
    Filter.Tendsto (fun n => ‖positiveEnergyTail hs hwell hhalf n‖)
      Filter.atTop (nhds 0) := by
  apply squeeze_zero (fun _ => norm_nonneg _) ?_
    (finite_energy_right_tail_norm_zero hs hwell hhalf)
  intro n
  exact (positive_restriction_norm _).trans (le_of_eq (lattice_shift_norm _ _))

end
end Pinning.Lattice
