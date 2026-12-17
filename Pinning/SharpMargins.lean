import Pinning.SharpRemainders
import Pinning.BroadGraph
import Mathlib.Tactic.GCongr

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def sharpRayMargin (alpha b M P Gamma r d : ℝ) :=
  (b-alpha)/M-r^4*Gamma/(12*d)*Real.exp (P*r/Real.sqrt d)
def sharpHubMargin (alpha b M P Theta r d : ℝ) :=
  (r-2)*Real.sqrt d+(b-alpha)/M-
    (r^3+2)*Theta/(6*Real.sqrt d)*Real.exp (P*r/Real.sqrt d)

theorem sharp_profile_second_order_uniform {b P Theta x y L : ℝ}
    (hb₀ : 0 < b) (hbhalf : b < 1/2) (hP : 0 ≤ P) (hTheta : 0 ≤ Theta)
    (hcurv : ∀ s, |broadAcceleration b s| ≤ P*broadVelocity b s)
    (hthird : ∀ s, s ≠ 0 → |broadCurvatureScale b s*f' b (broadProfile b s)| ≤ Theta)
    (hL : |y-x| ≤ L) :
    |broadProfile b y-(broadProfile b x+(y-x)*broadVelocity b x+
      (y-x)^2*broadAcceleration b x/2)| ≤
      (Theta*Real.exp (P*L)*broadVelocity b x)*|y-x|^3/6 := by
  apply (sharp_profile_second_order hb₀ hbhalf hP hTheta hcurv hthird).trans
  have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL hP)
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex hTheta)
    (broad_profile_range (s:=x) hb₀ hbhalf).2.2.le
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by norm_num)

theorem sharp_hub_diffusion {b P Theta s r d : ℝ}
    (hb₀ : 0 < b) (hbhalf : b < 1/2) (hP : 0 ≤ P) (hTheta : 0 ≤ Theta)
    (hcurv : ∀ s, |broadAcceleration b s| ≤ P*broadVelocity b s)
    (hthird : ∀ s, s ≠ 0 → |broadCurvatureScale b s*f' b (broadProfile b s)| ≤ Theta)
    (hr : 1 ≤ r) (hd : 0 < d) :
    (r-2)*Real.sqrt d*broadVelocity b s+(r^2+2)/2*broadAcceleration b s-
      (r^3+2)*Theta/(6*Real.sqrt d)*Real.exp (P*r/Real.sqrt d)*broadVelocity b s ≤
    d*(broadProfile b (s+r/Real.sqrt d)+2*broadProfile b (s-1/Real.sqrt d)-3*broadProfile b s) := by
  have hroot := Real.sqrt_pos.mpr hd
  have hsquare := Real.sq_sqrt hd.le
  let K := Theta*Real.exp (P*r/Real.sqrt d)*broadVelocity b s
  have hi := sharp_profile_second_order_uniform (x:=s) (y:=s+r/Real.sqrt d)
    (L:=r/Real.sqrt d) hb₀ hbhalf hP hTheta hcurv hthird (by
      rw [show s+r/Real.sqrt d-s=r/Real.sqrt d by ring,abs_of_nonneg (by positivity)])
  have ho := sharp_profile_second_order_uniform (x:=s) (y:=s-1/Real.sqrt d)
    (L:=r/Real.sqrt d) hb₀ hbhalf hP hTheta hcurv hthird (by
      rw [show s-1/Real.sqrt d-s= -(1/Real.sqrt d) by ring,abs_neg,
        abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_right hr hroot.le)
  rw [show s+r/Real.sqrt d-s=r/Real.sqrt d by ring,
    abs_of_nonneg (by positivity : 0 ≤ r/Real.sqrt d)] at hi
  rw [show s-1/Real.sqrt d-s= -(1/Real.sqrt d) by ring,abs_neg,
    abs_of_pos (by positivity : 0 < 1/Real.sqrt d)] at ho
  have hi' : |broadProfile b (s+r/Real.sqrt d)-
      (broadProfile b s+r*(1/Real.sqrt d)*broadVelocity b s+
        (r*(1/Real.sqrt d))^2*broadAcceleration b s/2)| ≤ K*(r*(1/Real.sqrt d))^3/6 := by
    convert hi using 1 <;> (try dsimp [K]) <;> congr 1 <;> ring
  have ho' : |broadProfile b (s-1/Real.sqrt d)-
      (broadProfile b s-(1/Real.sqrt d)*broadVelocity b s+
        (1/Real.sqrt d)^2*broadAcceleration b s/2)| ≤ K*(1/Real.sqrt d)^3/6 := by
    convert ho using 1 <;> (try dsimp [K]) <;> congr 1 <;> ring
  have h := mul_le_mul_of_nonneg_left (hub_third_remainder hi' ho') hd.le
  have he₁ : d*((r-2)*(1/Real.sqrt d)*broadVelocity b s+
      (r^2+2)*(1/Real.sqrt d)^2*broadAcceleration b s/2-
        (r^3+2)*K*(1/Real.sqrt d)^3/6) =
      (r-2)*Real.sqrt d*broadVelocity b s+(r^2+2)/2*broadAcceleration b s-
        (r^3+2)*Theta/(6*Real.sqrt d)*Real.exp (P*r/Real.sqrt d)*broadVelocity b s := by
    nth_rw 1 [← hsquare]
    dsimp [K]; field_simp [hroot.ne'] <;> ring
  rw [he₁] at h
  exact h

theorem broad_acceleration_two_scale_coefficient {b c s : ℝ}
    (hb₀ : 0 < b) (hbhalf : b < 1/2) (hc₁ : 1 ≤ c) (hcR : c ≤ (scaleRatio b)^2) :
    0 ≤ c*broadAcceleration b s+f b (broadProfile b s) := by
  have hc₀ : 0 ≤ c := by linarith
  have hs := Real.sq_sqrt hc₀
  have hn := Real.sqrt_nonneg c
  have hr := scaleRatio_pos hb₀ hbhalf
  have h := broad_profile_two_scales (s:=s) (lambda:=Real.sqrt c) hb₀ hbhalf
    (by nlinarith) (by nlinarith)
  have he : deriv (deriv (broadProfile b)) s = broadAcceleration b s := by
    have hd : deriv (broadProfile b) = broadVelocity b :=
      funext (fun t => (broad_profile_calculus hb₀ hbhalf t).1.deriv)
    rw [hd,(broad_profile_calculus hb₀ hbhalf s).2.deriv]
  simpa only [he,hs] using h

theorem sharp_detuning_reserve {alpha b M s : ℝ}
    (hb₀ : 0 < b) (hbhalf : b < 1/2) (halpha : alpha ≤ b) (hM : 0 < M)
    (hslope : broadVelocity b s ≤ M*weight (broadProfile b s)) :
    (b-alpha)/M*broadVelocity b s ≤ f alpha (broadProfile b s)-f b (broadProfile b s) := by
  rw [detuning alpha b (broadProfile b s)]
  have h := mul_le_mul_of_nonneg_left hslope (div_nonneg (sub_nonneg.mpr halpha) hM.le)
  have he : (b-alpha)/M*M = b-alpha := by field_simp
  rw [← mul_assoc,he] at h
  linarith

theorem sharp_ray_margin {alpha b M P Gamma s lambda r d : ℝ}
    (hb₀ : 0 < b) (hbhalf : b < 1/2) (halpha : alpha ≤ b) (hM : 0 < M)
    (hP : 0 ≤ P) (hGamma : 0 ≤ Gamma)
    (hslope : ∀ s, broadVelocity b s ≤ M*weight (broadProfile b s))
    (hcurv : ∀ s, |broadAcceleration b s| ≤ P*broadVelocity b s)
    (hfourth : ∀ s, s ≠ 0 → -Gamma*broadVelocity b s ≤ iteratedDeriv 4 (broadProfile b) s)
    (hlambda : 1 ≤ lambda) (hlr : lambda ≤ r) (hrR : r ≤ scaleRatio b) (hd : 0 < d) :
    sharpRayMargin alpha b M P Gamma r d*broadVelocity b s ≤
      ray alpha d (broadProfile b (s-lambda/Real.sqrt d)) (broadProfile b s)
        (broadProfile b (s+lambda/Real.sqrt d)) := by
  have herr := sharp_profile_ray_error (s:=s) hb₀ hbhalf hP hGamma hcurv hfourth hd
    (show 0 ≤ lambda by linarith)
  have hscale := broad_acceleration_two_scale_coefficient (s:=s) (c:=lambda^2) hb₀ hbhalf
    (by nlinarith) (by nlinarith [scaleRatio_pos hb₀ hbhalf])
  have hdet := sharp_detuning_reserve hb₀ hbhalf halpha hM (hslope s)
  have hcoef : lambda^4*Gamma/(12*d)*Real.exp (P*lambda/Real.sqrt d) ≤
      r^4*Gamma/(12*d)*Real.exp (P*r/Real.sqrt d) := by gcongr
  have h := mul_le_mul_of_nonneg_right hcoef (broad_profile_range (s:=s) hb₀ hbhalf).2.2.le
  dsimp [sharpRayMargin,ray]; nlinarith

theorem sharp_hub_margin {alpha b M P Theta s r d : ℝ}
    (hb₀ : 0 < b) (hbhalf : b < 1/2) (halpha : alpha ≤ b) (hM : 0 < M)
    (hP : 0 ≤ P) (hTheta : 0 ≤ Theta)
    (hslope : ∀ s, broadVelocity b s ≤ M*weight (broadProfile b s))
    (hcurv : ∀ s, |broadAcceleration b s| ≤ P*broadVelocity b s)
    (hthird : ∀ s, s ≠ 0 → |broadCurvatureScale b s*f' b (broadProfile b s)| ≤ Theta)
    (hr : 2 < r) (hrR : r < scaleRatio b) (hd : 0 < d) :
    sharpHubMargin alpha b M P Theta r d*broadVelocity b s ≤
      hub alpha d (broadProfile b (s+r/Real.sqrt d)) (broadProfile b (s-1/Real.sqrt d))
        (broadProfile b (s-1/Real.sqrt d)) (broadProfile b s) := by
  have herr := sharp_hub_diffusion (s:=s) (r:=r) hb₀ hbhalf hP hTheta hcurv hthird (by linarith) hd
  have hc := junction_second_order_admissible hr hrR
  have hscale := broad_acceleration_two_scale_coefficient (s:=s) hb₀ hbhalf hc.1.le hc.2.le
  have hdet := sharp_detuning_reserve hb₀ hbhalf halpha hM (hslope s)
  dsimp [sharpHubMargin,hub]; nlinarith

theorem sharp_margins_monotone {alpha b M P Gamma Theta r D d : ℝ}
    (hr : 2 ≤ r) (hP : 0 ≤ P) (hGamma : 0 ≤ Gamma) (hTheta : 0 ≤ Theta)
    (hD : 0 < D) (hd : D ≤ d) :
    sharpRayMargin alpha b M P Gamma r D ≤ sharpRayMargin alpha b M P Gamma r d ∧
      sharpHubMargin alpha b M P Theta r D ≤ sharpHubMargin alpha b M P Theta r d := by
  have hd₀ := hD.trans_le hd
  have hsD := Real.sqrt_pos.mpr hD
  have hsd := Real.sqrt_pos.mpr hd₀
  have hs := Real.sqrt_le_sqrt hd
  have harg : P*r/Real.sqrt d ≤ P*r/Real.sqrt D :=
    div_le_div_of_nonneg_left (by positivity) hsD hs
  have he := Real.exp_le_exp.mpr harg
  have hRerr : r^4*Gamma/(12*d)*Real.exp (P*r/Real.sqrt d) ≤
      r^4*Gamma/(12*D)*Real.exp (P*r/Real.sqrt D) := by gcongr
  have hHerr : (r^3+2)*Theta/(6*Real.sqrt d)*Real.exp (P*r/Real.sqrt d) ≤
      (r^3+2)*Theta/(6*Real.sqrt D)*Real.exp (P*r/Real.sqrt D) := by gcongr
  have hlead : (r-2)*Real.sqrt D ≤ (r-2)*Real.sqrt d := by gcongr
  dsimp [sharpRayMargin,sharpHubMargin]; constructor <;> linarith

end
end Pinning.Lattice
