import Pinning.BroadJump

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def broadH (b : ℝ) := max (b^2/(1-b)) ((1-b)^2/(b*(scaleRatio b)^2))
def broadK (b : ℝ) := 1+4*broadH b
def broadCurvatureScale (b s : ℝ) := if s ≤ 0 then 1 else (scaleRatio b)⁻¹^2

theorem broad_curvature_scale_bounds {b s : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    0 ≤ broadCurvatureScale b s ∧ broadCurvatureScale b s ≤ 1 := by
  have hR := scaleRatio_pos hb₀ hbhalf
  have he := ratio_squared hb₀ hbhalf
  have hd : 0 < b^3*(2-b) := mul_pos (pow_pos hb₀ 3) (by linarith)
  have hp := div_pos (show 0 < 1-2*b by linarith) hd
  have hR₁ : 1 ≤ scaleRatio b := by nlinarith
  have hi : 0 ≤ (scaleRatio b)⁻¹ := inv_nonneg.mpr hR.le
  have hi₁ : (scaleRatio b)⁻¹ ≤ 1 := (inv_le_one₀ hR).mpr hR₁
  unfold broadCurvatureScale
  split_ifs <;> constructor <;> nlinarith

theorem broad_profile_squared_weighted_slope {b s : ℝ}
    (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    (broadVelocity b s)^2 ≤ broadH b*weight (broadProfile b s) := by
  have hb₁ : b < 1 := by linarith
  have hR := scaleRatio_pos hb₀ hbhalf
  have hu := broad_profile_range (s:=s) hb₀ hbhalf
  have hw := weight_nonneg hu.1.le hu.2.1.le
  have hv : broadVelocity b s = broadSlope b (broadProfile b s) := by
    rw [← (broad_profile_calculus hb₀ hbhalf s).1.deriv,broad_profile_slope_ODE hb₀ hbhalf]
  by_cases hs : s ≤ 0
  · have hub := (broad_profile_value_sides hb₀ hbhalf).1.mpr hs
    have hbnd := (low_slope_bounds hb₀.le hb₁.le hu.1.le hub).2
    have hav : |broadVelocity b s| ≤ Real.sqrt b*broadProfile b s := by
      rw [abs_of_pos hu.2.2,hv,broadSlope,if_pos hub]
      exact hbnd
    exact (low_squared_weighted_slope hb₀ hb₁ hu.1.le hub hav).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)
  · have hbu := (broad_profile_value_sides hb₀ hbhalf).2.mpr (le_of_not_ge hs)
    have hbnd := (high_slope_bounds hb₀.le hb₁.le hbu hu.2.1.le hR).2
    have hvR : |broadVelocity b s*scaleRatio b| ≤ Real.sqrt (1-b)*(1-broadProfile b s) := by
      rw [abs_of_pos (mul_pos hu.2.2 hR),hv,broadSlope,
        if_neg (not_le.mpr (by
          have hm := broad_profile_strictMono hb₀ hbhalf (lt_of_not_ge hs)
          simpa [broad_profile_initial hb₀ hbhalf] using hm))]
      have h := mul_le_mul_of_nonneg_right hbnd hR.le
      simpa [div_mul_cancel₀ _ hR.ne'] using h
    have hsq := high_squared_weighted_slope hb₀ hb₁ hbu hu.2.1.le hvR
    have hdivide := (le_div_iff₀ (sq_pos_of_pos hR)).mpr (by simpa [mul_pow] using hsq)
    have he : (((1-b)^2/b)*weight (broadProfile b s))/(scaleRatio b)^2 =
        ((1-b)^2/(b*(scaleRatio b)^2))*weight (broadProfile b s) := by ring
    rw [he] at hdivide
    exact hdivide.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw)

theorem broad_profile_fourth_formula {b s : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hs : s ≠ 0) :
    iteratedDeriv 4 (broadProfile b) s =
      -broadCurvatureScale b s*f'' b (broadProfile b s)*(broadVelocity b s)^2+
        (broadCurvatureScale b s)^2*f' b (broadProfile b s)*f b (broadProfile b s) := by
  have hcal := broad_profile_calculus hb₀ hbhalf s
  have hd := (((derivative_f' b (broadProfile b s)).comp s hcal.1).neg).mul hcal.2
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · have he : ∀ᶠ t in nhds s, iteratedDeriv 3 (broadProfile b) t =
        -f' b (broadProfile b t)*broadVelocity b t := by
      filter_upwards [Iio_mem_nhds hneg] with t ht
      exact broad_profile_third_left hb₀ hbhalf ht
    have h := (hd.congr_of_eventuallyEq he).deriv
    rw [show (4:ℕ)=3+1 from rfl,iteratedDeriv_succ,h]
    simp only [broadCurvatureScale,if_pos hneg.le,broadAcceleration,joinZero,
      broadLeftA,broadProfile,if_pos hneg.le] at *
    dsimp [Function.comp] at *
    simp only [joinZero,if_pos hneg.le]
    ring
  · have he : ∀ᶠ t in nhds s, iteratedDeriv 3 (broadProfile b) t =
        (-f' b (broadProfile b t)*broadVelocity b t)/(scaleRatio b)^2 := by
      filter_upwards [Ioi_mem_nhds hpos] with t ht
      exact broad_profile_third_right hb₀ hbhalf ht
    have h := ((hd.div_const ((scaleRatio b)^2)).congr_of_eventuallyEq he).deriv
    rw [show (4:ℕ)=3+1 from rfl,iteratedDeriv_succ,h]
    simp only [broadCurvatureScale,if_neg (not_le.mpr hpos),broadAcceleration,joinZero,
      broadRightA,broadProfile,if_neg (not_le.mpr hpos)] at *
    dsimp [Function.comp] at *
    simp only [joinZero,if_neg (not_le.mpr hpos)]
    simp only [div_eq_mul_inv,inv_pow]
    ring

theorem broad_profile_fourth_bound {b s : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hs : s ≠ 0) :
    |iteratedDeriv 4 (broadProfile b) s| ≤ broadK b*weight (broadProfile b s) := by
  have hu := broad_profile_range (s:=s) hb₀ hbhalf
  have hf := derivative_bounds hb₀.le (show b ≤ 1 by linarith) hu.1.le hu.2.1.le
  have hr := reaction_bound hb₀.le (show b ≤ 1 by linarith) hu.1.le hu.2.1.le
  have hc := broad_curvature_scale_bounds (s:=s) hb₀ hbhalf
  have hc₂ : (broadCurvatureScale b s)^2 ≤ 1 := by nlinarith
  have hv := broad_profile_squared_weighted_slope (s:=s) hb₀ hbhalf
  have hfirst : |-broadCurvatureScale b s*f'' b (broadProfile b s)*(broadVelocity b s)^2| ≤
      4*(broadVelocity b s)^2 := by
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hc.1,
      abs_of_nonneg (sq_nonneg (broadVelocity b s))]
    have hprod := mul_le_mul hc.2 hf.2 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    exact mul_le_mul_of_nonneg_right (by simpa using hprod) (sq_nonneg _)
  have hsecond : |(broadCurvatureScale b s)^2*f' b (broadProfile b s)*f b (broadProfile b s)| ≤
      weight (broadProfile b s) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (broadCurvatureScale b s))]
    have hprod := mul_le_mul hc₂ hf.1 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    exact (mul_le_mul_of_nonneg_right (by simpa using hprod) (abs_nonneg _)).trans
      (by simpa using hr)
  rw [broad_profile_fourth_formula hb₀ hbhalf hs]
  have h := (abs_add_le _ _).trans (add_le_add hfirst hsecond)
  unfold broadK
  nlinarith

end
end Pinning.Lattice
