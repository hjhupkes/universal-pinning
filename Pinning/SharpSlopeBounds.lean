import Pinning.BroadSlopeJoin

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem low_normalized_slope_square_identity (b u : ℝ) :
    b*qLow b u-((1-u)*(b-u))^2 =
      u*(b*(2-b)/6+(b-u)*(1-b/2+(b-u)*(2-u))) := by
  unfold qLow; ring

theorem low_normalized_slope_bound {b u : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1)
    (hu₀ : 0 ≤ u) (hub : u ≤ b) :
    0 ≤ (1-u)*(b-u)/Real.sqrt (qLow b u) ∧
      (1-u)*(b-u)/Real.sqrt (qLow b u) ≤ Real.sqrt b := by
  have hTwo : 0 < 2-b := by linarith
  have hq₀ : 0 < qLow b u := (by positivity : 0 < b*(2-b)/6).trans_le
    (qLow_bounds hb₀.le hb₁.le hu₀ hub).1
  have hq := Real.sqrt_pos.mpr hq₀
  have hn : 0 ≤ (1-u)*(b-u) := mul_nonneg (by linarith) (sub_nonneg.mpr hub)
  have hsq : ((1-u)*(b-u))^2 ≤ b*qLow b u := by
    rw [← sub_nonneg,low_normalized_slope_square_identity]
    exact mul_nonneg hu₀ (add_nonneg (by positivity)
      (mul_nonneg (sub_nonneg.mpr hub) (add_nonneg (by linarith)
        (mul_nonneg (sub_nonneg.mpr hub) (by linarith)))))
  refine ⟨div_nonneg hn hq.le,(div_le_iff₀ hq).mpr ?_⟩
  have he : (Real.sqrt b*Real.sqrt (qLow b u))^2 = b*qLow b u := by
    rw [mul_pow,Real.sq_sqrt hb₀.le,Real.sq_sqrt hq₀.le]
  have hp := mul_nonneg (Real.sqrt_nonneg b) hq.le
  nlinarith

theorem broad_low_slope_factor {b u : ℝ} (hu₀ : 0 ≤ u) :
    Real.sqrt (-2*potential b u) = u*Real.sqrt (qLow b u) := by
  rw [low_potential_factor,Real.sqrt_mul (sq_nonneg u),Real.sqrt_sq hu₀]

theorem broad_high_slope_factor {b u : ℝ} (hu₁ : u ≤ 1) :
    Real.sqrt (2*(potential b 1-potential b u)) =
      (1-u)*Real.sqrt (qLow (1-b) (1-u)) := by
  rw [high_potential_factor,Real.sqrt_mul (sq_nonneg (1-u)),Real.sqrt_sq (by linarith)]
  congr 2; unfold qHigh qLow; ring

theorem broad_scalar_endpoint_derivative_bound {b u : ℝ} (hb₀ : 0 < b)
    (hbhalf : b < 1/2) (hu₀ : 0 < u) (hu₁ : u < 1) :
    (u ≤ b → |deriv (broadSlope b) u| ≤ Real.sqrt b) ∧
    (b ≤ u → |deriv (broadSlope b) u| ≤ Real.sqrt (1-b)/scaleRatio b) := by
  have hR := scaleRatio_pos hb₀ hbhalf
  have hTwo : 0 < 2-b := by linarith
  by_cases hub : u = b
  · subst u
    rw [(broad_scalar_slope_derivative_at_join hb₀ hbhalf).deriv,abs_zero]
    exact ⟨fun _ => Real.sqrt_nonneg b,fun _ => div_nonneg (Real.sqrt_nonneg _) hR.le⟩
  rw [(broad_scalar_slope_derivative hb₀ hbhalf hu₀ hu₁ hub).deriv]
  constructor
  · intro hu
    have hq₀ : 0 < qLow b u := (by positivity : 0 < b*(2-b)/6).trans_le
      (qLow_bounds hb₀.le (by linarith) hu₀.le hu).1
    have hq := Real.sqrt_pos.mpr hq₀
    have he : -broadScalarScale b u*f b u/broadSlope b u =
        (1-u)*(b-u)/Real.sqrt (qLow b u) := by
      simp only [broadScalarScale,broadSlope,if_pos hu,broad_low_slope_factor hu₀.le]
      unfold f; field_simp [hu₀.ne',hq.ne'] <;> ring
    rw [he,abs_of_nonneg (low_normalized_slope_bound hb₀ (by linarith) hu₀.le hu).1]
    exact (low_normalized_slope_bound hb₀ (by linarith) hu₀.le hu).2
  · intro hu
    have hp₀ : 0 < 1-b := by linarith
    have hp₁ : 1-b < 1 := by linarith
    have hz₀ : 0 < 1-u := by linarith
    have hz : 1-u ≤ 1-b := by linarith
    have hTwo' : 0 < 2-(1-b) := by linarith
    have hq₀ : 0 < qLow (1-b) (1-u) := (by positivity : 0 < (1-b)*(2-(1-b))/6).trans_le
      (qLow_bounds hp₀.le hp₁.le hz₀.le hz).1
    have hq := Real.sqrt_pos.mpr hq₀
    have he : -broadScalarScale b u*f b u/broadSlope b u =
        -((1-(1-u))*((1-b)-(1-u))/Real.sqrt (qLow (1-b) (1-u)))/scaleRatio b := by
      simp only [broadScalarScale,broadSlope,if_neg (not_le.mpr (lt_of_le_of_ne hu (Ne.symm hub))),
        broad_high_slope_factor hu₁.le]
      unfold f; field_simp [hz₀.ne',hq.ne',hR.ne'] <;> ring
    rw [he,abs_div,abs_neg,abs_of_pos hR,
      abs_of_nonneg (low_normalized_slope_bound hp₀ hp₁ hz₀.le hz).1]
    exact div_le_div_of_nonneg_right (low_normalized_slope_bound hp₀ hp₁ hz₀.le hz).2 hR.le

theorem sharp_uniform_P {b u : ℝ} (hb₀ : 0 < b) (hb : b ≤ 3/8)
    (hR : 2 ≤ scaleRatio b) (hu₀ : 0 < u) (hu₁ : u < 1) :
    |deriv (broadSlope b) u| ≤ 2/3 := by
  have hbhalf : b < 1/2 := by linarith
  have h := broad_scalar_endpoint_derivative_bound hb₀ hbhalf hu₀ hu₁
  rcases le_total u b with hub | hbu
  · apply (h.1 hub).trans
    have hs := Real.sq_sqrt hb₀.le
    have hn := Real.sqrt_nonneg b
    nlinarith
  · apply (h.2 hbu).trans
    apply (div_le_iff₀ (scaleRatio_pos hb₀ hbhalf)).mpr
    have hs := Real.sq_sqrt (show 0 ≤ 1-b by linarith)
    have hn := Real.sqrt_nonneg (1-b)
    nlinarith

theorem sharp_uniform_Theta {b u : ℝ} (hb₀ : 0 < b) (hb : b ≤ 2/5)
    (hR : 2 ≤ scaleRatio b) (hu₀ : 0 < u) (hu₁ : u < 1) :
    |broadScalarScale b u*f' b u| ≤ 2/5 := by
  have hbhalf : b < 1/2 := by linarith
  have hRp := scaleRatio_pos hb₀ hbhalf
  by_cases hub : u ≤ b
  · simp only [broadScalarScale,if_pos hub,one_mul]
    apply abs_le.mpr
    have hlow : -b ≤ f' b u := by
      have h := mul_nonneg hu₀.le (show 0 ≤ 2*(1+b)-3*u by linarith)
      unfold f'; nlinarith
    have hhigh : f' b u ≤ 1/3 := by
      have h := mul_nonneg hb₀.le (show 0 ≤ 1-b by linarith)
      unfold f'; nlinarith [sq_nonneg (3*u-(1+b))]
    constructor <;> linarith
  · simp only [broadScalarScale,if_neg hub,abs_mul]
    rw [abs_of_nonneg (sq_nonneg ((scaleRatio b)⁻¹))]
    have hf := (derivative_bounds hb₀.le (show b ≤ 1 by linarith) hu₀.le hu₁.le).1
    have hi : 0 ≤ (scaleRatio b)⁻¹ := inv_nonneg.mpr hRp.le
    have hi₂ : (scaleRatio b)⁻¹ ≤ 1/2 := by
      have h := (inv_le_inv₀ hRp (by norm_num : (0:ℝ) < 2)).mpr hR
      norm_num at h; exact h
    have hc : (scaleRatio b)⁻¹^2 ≤ 1/4 := by nlinarith
    have h := mul_le_mul hc hf (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)
    have h' : (scaleRatio b)⁻¹^2*|f' b u| ≤ 1/4 := by simpa using h
    linarith

end
end Pinning.Lattice
