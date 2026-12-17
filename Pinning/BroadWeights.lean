import Pinning.BroadProfile

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def broadM (b : ℝ) := max (Real.sqrt b/(1-b))
  (Real.sqrt (1-b)/(b*scaleRatio b))
def broadm (b : ℝ) := min (Real.sqrt (b*(2-b)/6))
  (Real.sqrt ((1-b^2)/6)/scaleRatio b)

theorem broad_constants_pos {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    0 < broadM b ∧ 0 < broadm b := by
  have hb₁ : b < 1 := by linarith
  have hR := scaleRatio_pos hb₀ hbhalf
  constructor
  · exact (div_pos (Real.sqrt_pos.mpr hb₀) (by linarith)).trans_le (le_max_left _ _)
  · unfold broadm
    apply lt_min
    · apply Real.sqrt_pos.mpr
      have hb₂ : 0 < 2-b := by linarith
      positivity
    · apply div_pos (Real.sqrt_pos.mpr _) hR
      have : b^2 < 1 := by nlinarith
      linarith

theorem broad_slope_weighted {b u : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    broadm b*weight u ≤ broadSlope b u ∧ broadSlope b u ≤ broadM b*weight u := by
  have hb₁ : b < 1 := by linarith
  have hR := scaleRatio_pos hb₀ hbhalf
  have hw := weight_nonneg hu₀ hu₁
  have hwu : weight u ≤ u := by dsimp [weight]; nlinarith [sq_nonneg u]
  have hwv : weight u ≤ 1-u := by
    have := mul_nonneg (sub_nonneg.mpr hu₁) (sub_nonneg.mpr hu₁)
    dsimp [weight]; nlinarith
  by_cases hub : u ≤ b
  · rw [broadSlope,if_pos hub]
    have hbnd := low_slope_bounds hb₀.le hb₁.le hu₀ hub
    constructor
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hw).trans
        ((mul_le_mul_of_nonneg_left hwu (Real.sqrt_nonneg _)).trans hbnd.1)
    · have hupp := low_weighted_slope hb₀ hb₁ hu₀ hub
        (v := Real.sqrt (-2*potential b u))
        (by simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using hbnd.2)
      rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hupp
      exact hupp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)
  · rw [broadSlope,if_neg hub]
    have hbu : b ≤ u := le_of_not_ge hub
    have hbnd := high_slope_bounds hb₀.le hb₁.le hbu hu₁ hR
    constructor
    · have hc : 0 ≤ Real.sqrt ((1-b^2)/6)/scaleRatio b :=
        div_nonneg (Real.sqrt_nonneg _) hR.le
      have h := mul_le_mul_of_nonneg_left hwv hc
      have he : Real.sqrt ((1-b^2)/6)/scaleRatio b*(1-u) =
          Real.sqrt ((1-b^2)/6)*(1-u)/scaleRatio b := by ring
      rw [he] at h
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hw).trans (h.trans hbnd.1)
    · have hbnd₁ := high_slope_bounds hb₀.le hb₁.le hbu hu₁ (show (0:ℝ)<1 by norm_num)
      have hupp := high_weighted_slope hb₀ hb₁ hbu hu₁
        (v := Real.sqrt (2*(potential b 1-potential b u)))
        (by simpa only [div_one,abs_of_nonneg (Real.sqrt_nonneg _)] using hbnd₁.2)
      rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hupp
      have h := div_le_div_of_nonneg_right hupp hR.le
      have he : (Real.sqrt (1-b)/b*weight u)/scaleRatio b =
          Real.sqrt (1-b)/(b*scaleRatio b)*weight u := by ring
      rw [he] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw)

theorem broad_profile_weighted_slope {b s : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    broadm b*weight (broadProfile b s) ≤ deriv (broadProfile b) s ∧
      |deriv (broadProfile b) s| ≤ broadM b*weight (broadProfile b s) := by
  have hr := broad_profile_range (s:=s) hb₀ hbhalf
  rw [(broad_profile_calculus hb₀ hbhalf s).1.deriv,abs_of_pos hr.2.2]
  rw [← (broad_profile_calculus hb₀ hbhalf s).1.deriv,broad_profile_slope_ODE hb₀ hbhalf]
  exact broad_slope_weighted hb₀ hbhalf hr.1.le hr.2.1.le

theorem broad_profile_log_weight_bound {b s : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    |deriv (fun t => Real.log (weight (broadProfile b t))) s| ≤ broadM b := by
  have hr := broad_profile_range (s:=s) hb₀ hbhalf
  exact log_weight_slope_bound
    (broad_profile_calculus hb₀ hbhalf s).1.differentiableAt.hasDerivAt
    ⟨hr.1,hr.2.1⟩ (broad_profile_weighted_slope hb₀ hbhalf).2

theorem broad_profile_log_lipschitz {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    LipschitzOnWith ⟨broadM b,(broad_constants_pos hb₀ hbhalf).1.le⟩
      (fun t => Real.log (weight (broadProfile b t))) Set.univ := by
  apply (convex_univ : Convex ℝ (Set.univ : Set ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := fun x => deriv (fun t => Real.log (weight (broadProfile b t))) x)
  · intro x _
    have hr := broad_profile_range (s:=x) hb₀ hbhalf
    exact (log_weight_hasDerivAt (broad_profile_calculus hb₀ hbhalf x).1
      ⟨hr.1,hr.2.1⟩).differentiableAt.hasDerivAt.hasDerivWithinAt
  · intro x _
    apply NNReal.coe_le_coe.mp
    exact broad_profile_log_weight_bound hb₀ hbhalf

theorem broad_profile_weight_transfer {b x y : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    weight (broadProfile b y) ≤
      Real.exp (broadM b*|y-x|)*weight (broadProfile b x) := by
  have hdist := (broad_profile_log_lipschitz hb₀ hbhalf).dist_le_mul y (Set.mem_univ _) x (Set.mem_univ _)
  change |Real.log (weight (broadProfile b y))-Real.log (weight (broadProfile b x))| ≤
    broadM b*|y-x| at hdist
  have hle := (le_abs_self _).trans hdist
  have hex := Real.exp_le_exp.mpr (show Real.log (weight (broadProfile b y)) ≤
      Real.log (weight (broadProfile b x))+broadM b*|y-x| by linarith)
  have hxr := broad_profile_range (s:=x) hb₀ hbhalf
  have hyr := broad_profile_range (s:=y) hb₀ hbhalf
  rw [Real.exp_add,Real.exp_log (weight_pos hxr.1 hxr.2.1),
    Real.exp_log (weight_pos hyr.1 hyr.2.1)] at hex
  simpa [mul_comm] using hex

end
end Pinning.Lattice
