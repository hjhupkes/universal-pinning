import Pinning.BroadFirstOrder

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem broad_hub_unscaled_difference {b s h r : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hh : 0 ≤ h) (hr : 0 ≤ r) (hh₁ : h ≤ 1) (hrh : r*h ≤ 1) :
    ((r-2)*h-broadP b*Real.exp (broadP b)*(r^2+2)*h^2/2)*broadVelocity b s ≤
      broadProfile b (s+r*h)+2*broadProfile b (s-h)-3*broadProfile b s := by
  have hp := broad_profile_first_order_unit_remainder (x:=s) (y:=s+r*h) hb₀ hbhalf
    (by simpa [show s+r*h-s=r*h by ring,abs_of_nonneg (mul_nonneg hr hh)] using hrh)
  have hm := broad_profile_first_order_unit_remainder (x:=s) (y:=s-h) hb₀ hbhalf
    (by simpa [show s-h-s = -h by ring,abs_neg,abs_of_nonneg hh] using hh₁)
  have hp' := (abs_le.mp hp).1
  have hm' := (abs_le.mp hm).1
  nlinarith

theorem broad_hub_diffusion_difference {b s d r : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hd : 0 < d) (hr : 2 < r) (hstep : r^2 ≤ d) :
    (Real.sqrt d*(r-2)-broadP b*Real.exp (broadP b)*(r^2+2)/2)*broadVelocity b s ≤
      d*(broadProfile b (s+r/Real.sqrt d)+2*broadProfile b (s-1/Real.sqrt d)-3*broadProfile b s) := by
  have hroot := Real.sq_sqrt hd.le
  have hrootpos := Real.sqrt_pos.mpr hd
  have hrroot : r ≤ Real.sqrt d := by nlinarith [Real.sqrt_nonneg d]
  have hh : (1:ℝ)/Real.sqrt d ≤ 1 := (div_le_one hrootpos).mpr (by linarith)
  have hrh : r*(1/Real.sqrt d) ≤ 1 := by
    rw [mul_one_div]; exact (div_le_one hrootpos).mpr hrroot
  have h := broad_hub_unscaled_difference (s:=s) hb₀ hbhalf
    (div_nonneg (by norm_num) hrootpos.le) (by linarith) hh hrh
  have hmul := mul_le_mul_of_nonneg_left h hd.le
  have hd₁ : d*(1/Real.sqrt d) = Real.sqrt d := by
    rw [mul_one_div]; apply (div_eq_iff hrootpos.ne').mpr; nlinarith
  have hd₂ : d*(1/Real.sqrt d)^2 = 1 := by
    rw [div_pow,Real.sq_sqrt hd.le]; field_simp
  have he : d*(((r-2)*(1/Real.sqrt d)-broadP b*Real.exp (broadP b)*(r^2+2)*(1/Real.sqrt d)^2/2)*
      broadVelocity b s) =
      (Real.sqrt d*(r-2)-broadP b*Real.exp (broadP b)*(r^2+2)/2)*broadVelocity b s := by
    calc
      _ = ((d*(1/Real.sqrt d))*(r-2)-(d*(1/Real.sqrt d)^2)*
        (broadP b*Real.exp (broadP b)*(r^2+2)/2))*broadVelocity b s := by ring
      _ = _ := by rw [hd₁,hd₂]; ring
  rw [he] at hmul
  simpa only [mul_one_div] using hmul

theorem broad_profile_reaction_lower {alpha b s : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (halpha : 0 ≤ alpha) :
    -(alpha/broadm b)*broadVelocity b s ≤ f alpha (broadProfile b s) := by
  have hm := (broad_constants_pos hb₀ hbhalf).2
  have hu := broad_profile_range (s:=s) hb₀ hbhalf
  have hw := weight_nonneg hu.1.le hu.2.1.le
  have hv := (broad_profile_weighted_slope (s:=s) hb₀ hbhalf).1
  rw [(broad_profile_calculus hb₀ hbhalf s).1.deriv] at hv
  have h := mul_le_mul_of_nonneg_left hv (div_nonneg halpha hm.le)
  have he : alpha/broadm b*broadm b = alpha := by field_simp
  rw [← mul_assoc,he] at h
  have hp := mul_nonneg hw hu.1.le
  dsimp [f,weight] at *
  nlinarith

theorem broad_hub_subsolution {alpha b s d r v : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (halpha : 0 ≤ alpha) (hd : 0 < d) (hr : 2 < r) (hstep : r^2 ≤ d)
    (hflux : broadP b*Real.exp (broadP b)*(r^2+2)/2+alpha/broadm b+v ≤ Real.sqrt d*(r-2)) :
    v*broadVelocity b s ≤
      hub alpha d (broadProfile b (s+r/Real.sqrt d)) (broadProfile b (s-1/Real.sqrt d))
        (broadProfile b (s-1/Real.sqrt d)) (broadProfile b s) := by
  have hdiff := broad_hub_diffusion_difference (s:=s) hb₀ hbhalf hd hr hstep
  have hreact := broad_profile_reaction_lower (s:=s) hb₀ hbhalf halpha
  have hfluxv := mul_le_mul_of_nonneg_right hflux (broad_profile_range (s:=s) hb₀ hbhalf).2.2.le
  dsimp [hub]
  nlinarith

theorem broad_hub_square_subsolution {alpha b s d r v : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (halpha : 0 ≤ alpha) (hd : 0 < d) (hr : 2 < r) (hv : 0 ≤ v) (hstep : r^2 ≤ d)
    (hD : ((broadP b*Real.exp (broadP b)*(r^2+2)/2+alpha/broadm b+v)/(r-2))^2 ≤ d) :
    v*broadVelocity b s ≤
      hub alpha d (broadProfile b (s+r/Real.sqrt d)) (broadProfile b (s-1/Real.sqrt d))
        (broadProfile b (s-1/Real.sqrt d)) (broadProfile b s) := by
  have hden : 0 < r-2 := by linarith
  have hnum : 0 ≤ broadP b*Real.exp (broadP b)*(r^2+2)/2+alpha/broadm b+v := by
    have hP := broadP_nonneg b
    have hm := (broad_constants_pos hb₀ hbhalf).2
    positivity
  have hq := div_nonneg hnum hden.le
  have hroot := Real.sq_sqrt hd.le
  have hle : (broadP b*Real.exp (broadP b)*(r^2+2)/2+alpha/broadm b+v)/(r-2) ≤ Real.sqrt d := by
    nlinarith [Real.sqrt_nonneg d]
  exact broad_hub_subsolution hb₀ hbhalf halpha hd hr hstep ((div_le_iff₀ hden).mp hle)

end
end Pinning.Lattice
