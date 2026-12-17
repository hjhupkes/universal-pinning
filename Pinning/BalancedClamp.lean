import Pinning.BalancedAction
import Mathlib.Algebra.Order.Group.MinMax

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def balancedClamp (x : ℝ) : ℝ := max 0 (min x 1)

theorem balanced_clamp_range (x : ℝ) :
    0 ≤ balancedClamp x ∧ balancedClamp x ≤ 1 := by
  dsimp [balancedClamp]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem balanced_clamp_fixed {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    balancedClamp x = x := by simp [balancedClamp,min_eq_left hx1,max_eq_right hx]

theorem balanced_clamp_well (x : ℝ) : balancedWell (balancedClamp x) ≤ balancedWell x := by
  by_cases hx : x < 0
  · have hc : balancedClamp x=0 := by simp [balancedClamp,min_eq_left (by linarith : x ≤ 1),hx.le]
    rw [hc]; simpa [balancedWell] using balanced_well_nonneg x
  · by_cases hx1 : 1 < x
    · have hc : balancedClamp x=1 := by simp [balancedClamp,min_eq_right hx1.le]
      rw [hc]; simpa [balancedWell] using balanced_well_nonneg x
    · rw [balanced_clamp_fixed (le_of_not_gt hx) (le_of_not_gt hx1)]

theorem balanced_clamp_abs_sub (x y : ℝ) :
    |balancedClamp x-balancedClamp y| ≤ |x-y| := by
  have h1 := abs_max_sub_max_le_abs (min x 1) (min y 1) 0
  have h2 := abs_min_sub_min_le_max x 1 y 1
  simp only [sub_self,abs_zero,max_eq_left (abs_nonneg (x-y))] at h2
  simpa only [balancedClamp,max_comm] using h1.trans h2

theorem balanced_clamp_action_term {d : ℝ} (hd : 0 ≤ d) (u : ℤ → ℝ) (k : ℤ) :
    balancedActionTerm d (fun j => balancedClamp (u j)) k ≤ balancedActionTerm d u k := by
  have hs := balanced_clamp_abs_sub (u (k+1)) (u k)
  have hsq : (balancedClamp (u (k+1))-balancedClamp (u k))^2 ≤
      (u (k+1)-u k)^2 := by
    nlinarith [sq_abs (u (k+1)-u k),
      sq_abs (balancedClamp (u (k+1))-balancedClamp (u k)), abs_nonneg (u (k+1)-u k),
      abs_nonneg (balancedClamp (u (k+1))-balancedClamp (u k))]
  exact add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity)) (balanced_clamp_well _)

/-- Pointwise clamping decreases the actual infinite nonnegative action. -/
theorem balanced_clamp_action {d : ℝ} (hd : 0 ≤ d) (u : ℤ → ℝ) :
    balancedAction d (fun j => balancedClamp (u j)) ≤ balancedAction d u := by
  exact tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (balanced_clamp_action_term hd u k)

theorem balanced_clamp_summable {d : ℝ} (hd : 0 ≤ d) {u : ℤ → ℝ}
    (hu : Summable (balancedActionTerm d u)) :
    Summable (balancedActionTerm d (fun j => balancedClamp (u j))) := by
  exact Summable.of_nonneg_of_le (fun k => balanced_action_term_nonneg hd _ k)
    (balanced_clamp_action_term hd u) hu

theorem balanced_clamp_end_states {u : ℤ → ℝ}
    (hl : Filter.Tendsto u Filter.atBot (nhds 1))
    (hr : Filter.Tendsto u Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j => balancedClamp (u j)) Filter.atBot (nhds 1) ∧
      Filter.Tendsto (fun j => balancedClamp (u j)) Filter.atTop (nhds 0) := by
  have hc : Continuous balancedClamp := by unfold balancedClamp; fun_prop
  constructor
  · simpa [Function.comp_def,balancedClamp] using (hc.tendsto 1).comp hl
  · simpa [Function.comp_def,balancedClamp] using (hc.tendsto 0).comp hr

end
end Pinning.Lattice
