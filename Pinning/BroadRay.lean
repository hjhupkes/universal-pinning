import Pinning.BroadTaylor

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem broad_ray_margin {alpha b s d lambda : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (halpha : alpha < b) (hd : 0 < d) (hlambda : 1 ≤ lambda)
    (hlambdaR : lambda ≤ scaleRatio b) (hstep : lambda^2 ≤ d)
    (hD : lambda^4*broadK b*Real.exp (broadM b)/(3*(b-alpha)) ≤ d) :
    (b-alpha)/2*weight (broadProfile b s) ≤
      ray alpha d (broadProfile b (s-lambda/Real.sqrt d)) (broadProfile b s)
        (broadProfile b (s+lambda/Real.sqrt d))-
      ((b-alpha)/(4*broadM b))*broadVelocity b s := by
  have hM := (broad_constants_pos hb₀ hbhalf).1
  have hdelta : 0 < b-alpha := sub_pos.mpr halpha
  have hroot := Real.sq_sqrt hd.le
  have hq : lambda/Real.sqrt d ≤ 1 := by
    apply (div_le_one (Real.sqrt_pos.mpr hd)).mpr
    nlinarith [Real.sqrt_nonneg d]
  have herr := broad_profile_ray_error (s:=s) hb₀ hbhalf hd (by linarith) hq
  have hscale := broad_profile_two_scales (s:=s) hb₀ hbhalf hlambda hlambdaR
  have hu := broad_profile_range (s:=s) hb₀ hbhalf
  have hw := weight_nonneg hu.1.le hu.2.1.le
  have hcoef : lambda^4*broadK b*Real.exp (broadM b)/(12*d) ≤ (b-alpha)/4 := by
    have h := (div_le_iff₀ (show 0 < 3*(b-alpha) by positivity)).mp hD
    apply (div_le_iff₀ (show 0 < 12*d by positivity)).mpr
    nlinarith
  have hcoefw := mul_le_mul_of_nonneg_right hcoef hw
  have ht := (broad_profile_weighted_slope (s:=s) hb₀ hbhalf).2
  rw [abs_of_pos (by
    rw [(broad_profile_calculus hb₀ hbhalf s).1.deriv]
    exact hu.2.2)] at ht
  rw [(broad_profile_calculus hb₀ hbhalf s).1.deriv] at ht
  have htime := mul_le_mul_of_nonneg_left ht
    (div_nonneg hdelta.le (by positivity : 0 ≤ 4*broadM b))
  have hvM : (b-alpha)/(4*broadM b)*broadM b = (b-alpha)/4 := by field_simp
  rw [← mul_assoc,hvM] at htime
  dsimp [ray]
  rw [detuning alpha b (broadProfile b s)]
  linarith

theorem broad_ray_strict_subsolution {alpha b s d lambda : ℝ} (hb₀ : 0 < b)
    (hbhalf : b < 1/2) (halpha : alpha < b) (hd : 0 < d) (hlambda : 1 ≤ lambda)
    (hlambdaR : lambda ≤ scaleRatio b) (hstep : lambda^2 ≤ d)
    (hD : lambda^4*broadK b*Real.exp (broadM b)/(3*(b-alpha)) ≤ d) :
    ((b-alpha)/(4*broadM b))*broadVelocity b s <
      ray alpha d (broadProfile b (s-lambda/Real.sqrt d)) (broadProfile b s)
        (broadProfile b (s+lambda/Real.sqrt d)) := by
  have hu := broad_profile_range (s:=s) hb₀ hbhalf
  have hpos : 0 < (b-alpha)/2*weight (broadProfile b s) :=
    mul_pos (by linarith) (weight_pos hu.1 hu.2.1)
  have h := broad_ray_margin (s:=s) hb₀ hbhalf halpha hd hlambda hlambdaR hstep hD
  linarith

theorem broad_two_ray_margins {alpha b s d r : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (halpha : alpha < b) (hd : 0 < d) (hr : 2 < r) (hrR : r ≤ scaleRatio b)
    (hstep : r^2 ≤ d) (hD : r^4*broadK b*Real.exp (broadM b)/(3*(b-alpha)) ≤ d) :
    (b-alpha)/2*weight (broadProfile b s) ≤
      ray alpha d (broadProfile b (s-1/Real.sqrt d)) (broadProfile b s)
        (broadProfile b (s+1/Real.sqrt d))-((b-alpha)/(4*broadM b))*broadVelocity b s ∧
    (b-alpha)/2*weight (broadProfile b s) ≤
      ray alpha d (broadProfile b (s-r/Real.sqrt d)) (broadProfile b s)
        (broadProfile b (s+r/Real.sqrt d))-((b-alpha)/(4*broadM b))*broadVelocity b s := by
  have hr₂ : 4 < r^2 := by nlinarith
  have hr₄ : (1:ℝ)^4 ≤ r^4 := by nlinarith [sq_nonneg (r^2-1)]
  have hKexp : 0 ≤ broadK b*Real.exp (broadM b) :=
    mul_nonneg (broadK_nonneg hb₀ hbhalf) (Real.exp_pos _).le
  have h₁ : (1:ℝ)^4*broadK b*Real.exp (broadM b)/(3*(b-alpha)) ≤ d := by
    apply le_trans _ hD
    apply div_le_div_of_nonneg_right _ (by linarith)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hr₄ hKexp
  exact ⟨broad_ray_margin hb₀ hbhalf halpha hd le_rfl (by linarith) (by norm_num; linarith) h₁,
    broad_ray_margin hb₀ hbhalf halpha hd (by linarith) hrR hstep hD⟩

theorem broad_translated_hasDerivAt {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (v offset t : ℝ) :
    HasDerivAt (fun u => broadProfile b (v*u+offset))
      (v*broadVelocity b (v*t+offset)) t := by
  convert (broad_profile_calculus hb₀ hbhalf (v*t+offset)).1.comp t
    (((hasDerivAt_id t).const_mul v).add_const offset) using 1 <;>
    (try funext u) <;> (try dsimp [Function.comp,id]) <;> ring

end
end Pinning.Lattice
