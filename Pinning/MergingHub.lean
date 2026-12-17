import Pinning.BroadUniform

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def mergingD (alpha b : ℝ) := max 1 (max
  (broadK b*Real.exp (broadM b)/(3*(b-alpha)))
  ((3*broadP b*Real.exp (broadP b)/2+alpha/broadm b+broadSpeed alpha b)^2))

theorem scaleRatio_above_one {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    1 < scaleRatio b := by
  have hs := ratio_squared hb₀ hbhalf
  have hd : 0 < b^3*(2-b) := mul_pos (pow_pos hb₀ 3) (by linarith)
  have hp := div_pos (show 0 < 1-2*b by linarith) hd
  have hpos := scaleRatio_pos hb₀ hbhalf
  nlinarith

theorem merging_D_constraints {alpha b d : ℝ} (hD : mergingD alpha b ≤ d) :
    0 < d ∧ 1 ≤ d ∧ broadK b*Real.exp (broadM b)/(3*(b-alpha)) ≤ d ∧
      (3*broadP b*Real.exp (broadP b)/2+alpha/broadm b+broadSpeed alpha b)^2 ≤ d := by
  have h₁ : (1:ℝ) ≤ d := (le_max_left _ _).trans hD
  have h₂ := (le_max_right _ _).trans hD
  exact ⟨by linarith,h₁,(le_max_left _ _).trans h₂,(le_max_right _ _).trans h₂⟩

theorem merging_hub_difference {b s d : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hd : 0 < d) (hstep : 1 ≤ d) :
    (Real.sqrt d-3*broadP b*Real.exp (broadP b)/2)*broadVelocity b s ≤
      d*(2*broadProfile b (s+1/Real.sqrt d)+broadProfile b (s-1/Real.sqrt d)-3*broadProfile b s) := by
  have hroot := Real.sq_sqrt hd.le
  have hrootpos := Real.sqrt_pos.mpr hd
  have hh : (1:ℝ)/Real.sqrt d ≤ 1 := (div_le_one hrootpos).mpr (by nlinarith [hrootpos])
  have hp := broad_profile_first_order_unit_remainder (x:=s) (y:=s+1/Real.sqrt d) hb₀ hbhalf
    (by rw [show s+1/Real.sqrt d-s=1/Real.sqrt d by ring,
      abs_of_pos (one_div_pos.mpr hrootpos)]; exact hh)
  have hm := broad_profile_first_order_unit_remainder (x:=s) (y:=s-1/Real.sqrt d) hb₀ hbhalf
    (by rw [show s-1/Real.sqrt d-s = -(1/Real.sqrt d) by ring,abs_neg,
      abs_of_pos (one_div_pos.mpr hrootpos)]; exact hh)
  have hraw : ((1/Real.sqrt d)-3*broadP b*Real.exp (broadP b)*(1/Real.sqrt d)^2/2)*broadVelocity b s ≤
      2*broadProfile b (s+1/Real.sqrt d)+broadProfile b (s-1/Real.sqrt d)-3*broadProfile b s := by
    nlinarith [(abs_le.mp hp).1,(abs_le.mp hm).1]
  have h := mul_le_mul_of_nonneg_left hraw hd.le
  have hd₁ : d*(1/Real.sqrt d) = Real.sqrt d := by
    rw [mul_one_div]; apply (div_eq_iff hrootpos.ne').mpr; nlinarith
  have hd₂ : d*(1/Real.sqrt d)^2 = 1 := by rw [div_pow,hroot]; field_simp
  have he : d*(((1/Real.sqrt d)-3*broadP b*Real.exp (broadP b)*(1/Real.sqrt d)^2/2)*broadVelocity b s) =
      (Real.sqrt d-3*broadP b*Real.exp (broadP b)/2)*broadVelocity b s := by
    calc
      _ = ((d*(1/Real.sqrt d))-(d*(1/Real.sqrt d)^2)*(3*broadP b*Real.exp (broadP b)/2))*
        broadVelocity b s := by ring
      _ = _ := by rw [hd₁,hd₂]; ring
  rwa [he] at h

theorem merging_hub_square_subsolution {alpha b s d v : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (halpha : 0 ≤ alpha) (hd : 0 < d) (hv : 0 ≤ v) (hstep : 1 ≤ d)
    (hD : (3*broadP b*Real.exp (broadP b)/2+alpha/broadm b+v)^2 ≤ d) :
    v*broadVelocity b s ≤
      hub alpha d (broadProfile b (s-1/Real.sqrt d)) (broadProfile b (s+1/Real.sqrt d))
        (broadProfile b (s+1/Real.sqrt d)) (broadProfile b s) := by
  have hnum : 0 ≤ 3*broadP b*Real.exp (broadP b)/2+alpha/broadm b+v := by
    have hP := broadP_nonneg b
    have hm := (broad_constants_pos hb₀ hbhalf).2
    positivity
  have hroot := Real.sq_sqrt hd.le
  have hflux : 3*broadP b*Real.exp (broadP b)/2+alpha/broadm b+v ≤ Real.sqrt d := by
    nlinarith [Real.sqrt_nonneg d]
  have hdiff := merging_hub_difference (s:=s) hb₀ hbhalf hd hstep
  have hr := broad_profile_reaction_lower (s:=s) hb₀ hbhalf halpha
  have hcoef := mul_le_mul_of_nonneg_right hflux (broad_profile_range (s:=s) hb₀ hbhalf).2.2.le
  dsimp [hub]
  nlinarith

end
end Pinning.Lattice
