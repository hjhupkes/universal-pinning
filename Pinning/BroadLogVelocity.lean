import Pinning.BroadFourth

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def broadP (b : ℝ) := max (Real.sqrt (6*b/(2-b)))
  (Real.sqrt (6*(1-b)/(1+b))/scaleRatio b)

theorem broadP_products {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    Real.sqrt (6*b/(2-b))*Real.sqrt (b*(2-b)/6) = b ∧
    Real.sqrt (6*(1-b)/(1+b))*Real.sqrt ((1-b^2)/6) = 1-b := by
  have hd : 0 < 2-b := by linarith
  have he : 0 < 1+b := by linarith
  have hb₁ : 0 < 1-b := by linarith
  have h₁ : (6*b/(2-b))*(b*(2-b)/6) = b^2 := by field_simp
  have h₂ : (6*(1-b)/(1+b))*((1-b^2)/6) = (1-b)^2 := by
    field_simp; ring
  constructor
  · rw [← Real.sqrt_mul (by positivity : 0 ≤ 6*b/(2-b)),h₁,Real.sqrt_sq hb₀.le]
  · rw [← Real.sqrt_mul (by positivity : 0 ≤ 6*(1-b)/(1+b)),h₂,
      Real.sqrt_sq (show 0 ≤ 1-b by linarith)]

theorem broad_reaction_branch_bounds {b u : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    (u ≤ b → |f b u| ≤ b*u) ∧ (b ≤ u → |f b u| ≤ (1-b)*(1-u)) := by
  have hw := weight_nonneg hu₀ hu₁
  constructor
  · intro hub
    have hf : f b u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr hub)
    rw [abs_of_nonpos hf]
    have hprod := mul_le_mul (show 1-u ≤ 1 by linarith) (show b-u ≤ b by linarith)
      (sub_nonneg.mpr hub) (by norm_num : (0:ℝ) ≤ 1)
    have h := mul_le_mul_of_nonneg_left hprod hu₀
    dsimp [f] at *
    nlinarith
  · intro hbu
    have hf : 0 ≤ f b u := mul_nonneg hw (sub_nonneg.mpr hbu)
    rw [abs_of_nonneg hf]
    have hprod := mul_le_mul hu₁ (show u-b ≤ 1-b by linarith)
      (sub_nonneg.mpr hbu) (by norm_num : (0:ℝ) ≤ 1)
    have h := mul_le_mul_of_nonneg_right hprod (sub_nonneg.mpr hu₁)
    dsimp [f] at *
    nlinarith

theorem broad_profile_relative_curvature {b s : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    |broadAcceleration b s| ≤ broadP b*broadVelocity b s := by
  have hb₁ : b < 1 := by linarith
  have hR := scaleRatio_pos hb₀ hbhalf
  have hu := broad_profile_range (s:=s) hb₀ hbhalf
  have hv : broadVelocity b s = broadSlope b (broadProfile b s) := by
    rw [← (broad_profile_calculus hb₀ hbhalf s).1.deriv,broad_profile_slope_ODE hb₀ hbhalf]
  have hprod := broadP_products hb₀ hbhalf
  have hf := broad_reaction_branch_bounds hb₀.le hb₁.le hu.1.le hu.2.1.le
  by_cases hs : s ≤ 0
  · have hub := (broad_profile_value_sides hb₀ hbhalf).1.mpr hs
    have hl := (low_slope_bounds hb₀.le hb₁.le hu.1.le hub).1
    have h := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (6*b/(2-b)))
    rw [← mul_assoc,hprod.1] at h
    have hvl : broadVelocity b s = Real.sqrt (-2*potential b (broadProfile b s)) := by
      rw [hv,broadSlope,if_pos hub]
    rw [← hvl] at h
    have ha : broadAcceleration b s = -f b (broadProfile b s) := by
      simp [broadAcceleration,broadLeftA,broadProfile,joinZero,hs]
    rw [ha,abs_neg]
    exact (hf.1 hub).trans (h.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hu.2.2.le))
  · have hbu := (broad_profile_value_sides hb₀ hbhalf).2.mpr (le_of_not_ge hs)
    have hub : ¬ broadProfile b s ≤ b := by
      exact fun h => hs ((broad_profile_value_sides hb₀ hbhalf).1.mp h)
    have hl := (high_slope_bounds hb₀.le hb₁.le hbu hu.2.1.le hR).1
    have hvl : broadVelocity b s =
        Real.sqrt (2*(potential b 1-potential b (broadProfile b s)))/scaleRatio b := by
      rw [hv,broadSlope,if_neg hub]
    rw [← hvl] at hl
    have h := mul_le_mul_of_nonneg_left hl
      (div_nonneg (Real.sqrt_nonneg (6*(1-b)/(1+b))) hR.le)
    have he : (Real.sqrt (6*(1-b)/(1+b))/scaleRatio b)*
        (Real.sqrt ((1-b^2)/6)*(1-broadProfile b s)/scaleRatio b) =
        (1-b)*(1-broadProfile b s)/(scaleRatio b)^2 := by
      rw [div_mul_div_comm]
      rw [show Real.sqrt (6*(1-b)/(1+b))*(Real.sqrt ((1-b^2)/6)*(1-broadProfile b s)) =
        (Real.sqrt (6*(1-b)/(1+b))*Real.sqrt ((1-b^2)/6))*(1-broadProfile b s) by ring,
        hprod.2,pow_two]
    rw [he] at h
    have ha : broadAcceleration b s = -f b (broadProfile b s)/(scaleRatio b)^2 := by
      simp [broadAcceleration,broadRightA,broadProfile,joinZero,hs]
    rw [ha,abs_div,abs_neg,abs_of_pos (sq_pos_of_pos hR)]
    exact (div_le_div_of_nonneg_right (hf.2 hbu) (sq_nonneg _)).trans
      (h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hu.2.2.le))

theorem broad_profile_log_velocity_bound {b s : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    |deriv (fun t => Real.log (broadVelocity b t)) s| ≤ broadP b := by
  have hpos := (broad_profile_range (s:=s) hb₀ hbhalf).2.2
  have hd := ((broad_profile_calculus hb₀ hbhalf s).2).log hpos.ne'
  rw [hd.deriv,abs_div,abs_of_pos hpos]
  exact (div_le_iff₀ hpos).mpr (broad_profile_relative_curvature hb₀ hbhalf)

end
end Pinning.Lattice
