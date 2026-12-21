import Pinning.BalancedUnrestricted

set_option autoImplicit false
noncomputable section
namespace Pinning.Lattice

/-- Varying one site of an unrestricted minimum gives the stationary equation there. -/
theorem balanced_minimum_stationary {d : ℝ} {u : ℤ → ℝ}
    (hl : Filter.Tendsto u Filter.atBot (nhds 0))
    (hr : Filter.Tendsto u Filter.atTop (nhds 1))
    (hsum : Summable (balancedActionTerm d u))
    (hmin : ∀ v : ℤ → ℝ, Filter.Tendsto v Filter.atBot (nhds 0) →
      Filter.Tendsto v Filter.atTop (nhds 1) → Summable (balancedActionTerm d v) →
      (∑' j, balancedActionTerm d u j) ≤ ∑' j, balancedActionTerm d v j)
    (k : ℤ) : lineResidual (1/2) d u k = 0 := by
  have hc : IsLocalMin (coordinateEnergy (1/2) d (u (k-1)) (u (k+1))) (u k) := by
    apply Filter.Eventually.of_forall
    intro t
    let v := Function.update u k t
    have hvl : Filter.Tendsto v Filter.atBot (nhds 0) := hl.congr'
      (Filter.eventually_atBot.mpr ⟨k-1,fun j hj => by
        simp only [v,Function.update_of_ne (show j ≠ k by omega)]⟩)
    have hvr : Filter.Tendsto v Filter.atTop (nhds 1) := hr.congr'
      (Filter.eventually_atTop.mpr ⟨k+1,fun j hj => by
        simp only [v,Function.update_of_ne (show j ≠ k by omega)]⟩)
    obtain ⟨hvsum,hdiff⟩ := balanced_coordinate_energy_difference hsum k t
    have hle := sub_nonneg.mpr (hmin _ hvl hvr hvsum)
    dsimp only [v] at hle
    rw [hdiff] at hle
    exact sub_nonneg.mp hle
  exact neg_eq_zero.mp (hc.hasDerivAt_eq_zero (coordinateEnergy_derivative _ _ _ _ _))

/-- If one forward difference vanishes, both adjacent differences vanish.
    Propagating the equality contradicts the distinct limits. -/
theorem stationary_monotone_strict {d : ℝ} (hd : 0 < d) {u : ℤ → ℝ}
    (hm : Monotone u) (hl : Filter.Tendsto u Filter.atBot (nhds 0))
    (hr : Filter.Tendsto u Filter.atTop (nhds 1))
    (hs : ∀ j, lineResidual (1/2) d u j = 0) : StrictMono u := by
  apply strictMono_int_of_lt_succ
  intro k
  apply lt_of_le_of_ne (hm (by omega))
  intro he
  have propagate (j : ℤ) (hj : u j = u (j+1)) :
      u (j-1) = u j ∧ u (j+1) = u (j+1+1) := by
    have h₀ := hs j
    have h₁ := hs (j+1)
    dsimp only [lineResidual,stationaryResidual] at h₀ h₁
    rw [show j+1-1=j by omega, ← hj] at h₁
    rw [← hj] at h₀
    have hzero : d * ((u j-u (j-1)) + (u (j+1+1)-u j)) = 0 := by linarith
    have hz := (mul_eq_zero.mp hzero).resolve_left hd.ne'
    have hprev := hm (show j-1 ≤ j by omega)
    have hnext := hm (show j ≤ j+1+1 by omega)
    constructor <;> linarith
  have hconst (j : ℤ) : u j = u k ∧ u j = u (j+1) := by
    induction j using Int.inductionOn' (b := k) with
    | zero => exact ⟨rfl,he⟩
    | succ i _ ih => exact ⟨ih.2.symm.trans ih.1,(propagate i ih.2).2⟩
    | pred i _ ih =>
      have hp := (propagate i ih.2).1
      exact ⟨hp.trans ih.1,by simpa using hp⟩
  have hc : u = fun _ => u k := funext fun j => (hconst j).1
  rw [hc] at hl hr
  exact zero_ne_one ((tendsto_nhds_unique hl tendsto_const_nhds).trans
    (tendsto_nhds_unique hr tendsto_const_nhds).symm)

/-- The balanced minimum is an increasing stationary front. -/
theorem exists_unrestricted_balanced_stationary_front {d : ℝ} (hd : 0 < d) :
    ∃ s : ℤ → ℝ, (∀ k, 0 < s k ∧ s k < 1) ∧ StrictMono s ∧
      (∀ k, lineResidual (1/2) d s k=0) ∧
      Summable (balancedActionTerm d s) ∧ (∑' k, balancedActionTerm d s k) ≤ d/2 ∧
      Filter.Tendsto s Filter.atBot (nhds 0) ∧ Filter.Tendsto s Filter.atTop (nhds 1) ∧
      (∀ v : ℤ → ℝ, Filter.Tendsto v Filter.atBot (nhds 0) →
        Filter.Tendsto v Filter.atTop (nhds 1) → Summable (balancedActionTerm d v) →
        (∑' k, balancedActionTerm d s k) ≤ ∑' k, balancedActionTerm d v k) := by
  obtain ⟨s,hs,hsum,hbound,hl,hr,hmin⟩ := exists_ordered_global_balanced_minimizer hd.le
  have hfree : ∀ v : ℤ → ℝ, Filter.Tendsto v Filter.atBot (nhds 0) →
      Filter.Tendsto v Filter.atTop (nhds 1) → Summable (balancedActionTerm d v) →
      (∑' k, balancedActionTerm d s k) ≤ ∑' k, balancedActionTerm d v k := by
    intro v hvl hvr hvsum
    apply ordered_balanced_minimum_unrestricted hd.le _ hvl hvr hvsum
    intro q hq hqm hql hqr hqsum
    have h := ENNReal.toReal_mono hqsum.tsum_ofReal_ne_top (hmin q hq hqm hql hqr)
    change (balancedAction d s).toReal ≤ (balancedAction d q).toReal at h
    simpa only [balanced_action_toReal hd.le] using h
  have hstat := balanced_minimum_stationary hl hr hsum hfree
  have hstrict := stationary_monotone_strict hd hs.2.1 hl hr hstat
  refine ⟨s,?_,hstrict,hstat,hsum,hbound,hl,hr,hfree⟩
  intro k
  exact ⟨(hs.1 (k-1)).1.trans_lt (hstrict (by omega)),
    (hstrict (show k < k+1 by omega)).trans_le (hs.1 (k+1)).2⟩

end Pinning.Lattice
