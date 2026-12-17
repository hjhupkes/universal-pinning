import Pinning.OneSidedTaylor
import Pinning.BroadFirstOrder

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem broad_velocity_transfer_of_bound {b P x y : ℝ}
    (hb₀ : 0 < b) (hbhalf : b < 1/2) (hP : 0 ≤ P)
    (hbound : ∀ s, |broadAcceleration b s| ≤ P*broadVelocity b s) :
    broadVelocity b y ≤ Real.exp (P*|y-x|)*broadVelocity b x := by
  have hl : LipschitzOnWith ⟨P,hP⟩ (fun t => Real.log (broadVelocity b t)) Set.univ := by
    apply (convex_univ : Convex ℝ (Set.univ : Set ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun t => broadAcceleration b t/broadVelocity b t)
    · intro t _
      exact (((broad_profile_calculus hb₀ hbhalf t).2).log
        (broad_profile_range (s:=t) hb₀ hbhalf).2.2.ne').hasDerivWithinAt
    · intro t _
      apply NNReal.coe_le_coe.mp
      change |broadAcceleration b t/broadVelocity b t| ≤ P
      rw [abs_div,abs_of_pos (broad_profile_range (s:=t) hb₀ hbhalf).2.2]
      exact (div_le_iff₀ (broad_profile_range (s:=t) hb₀ hbhalf).2.2).mpr (hbound t)
  have h := hl.dist_le_mul y (Set.mem_univ _) x (Set.mem_univ _)
  change |Real.log (broadVelocity b y)-Real.log (broadVelocity b x)| ≤ P*|y-x| at h
  have he := Real.exp_le_exp.mpr (show Real.log (broadVelocity b y) ≤
      Real.log (broadVelocity b x)+P*|y-x| by linarith [(le_abs_self _).trans h])
  rw [Real.exp_add,Real.exp_log (broad_profile_range (s:=x) hb₀ hbhalf).2.2,
    Real.exp_log (broad_profile_range (s:=y) hb₀ hbhalf).2.2] at he
  simpa [mul_comm] using he

theorem broad_acceleration_derivative_off_zero {b s : ℝ} (hb₀ : 0 < b)
    (hbhalf : b < 1/2) (hs : s ≠ 0) :
    HasDerivAt (broadAcceleration b)
      (-broadCurvatureScale b s*f' b (broadProfile b s)*broadVelocity b s) s := by
  have hc := broad_branch_acceleration_derivatives hb₀ hbhalf
  rcases lt_or_gt_of_ne hs with hn | hp
  · have he : ∀ᶠ t in nhds s, broadAcceleration b t = broadLeftA b t := by
      filter_upwards [Iio_mem_nhds hn] with t ht
      simp [broadAcceleration,joinZero,(show t < 0 from ht).le]
    simpa [broadCurvatureScale,broadProfile,broadVelocity,joinZero,hn.le] using
      (hc.1 s hn.le).congr_of_eventuallyEq he
  · have he : ∀ᶠ t in nhds s, broadAcceleration b t = broadRightA b t := by
      filter_upwards [Ioi_mem_nhds hp] with t ht
      simp [broadAcceleration,joinZero,not_le.mpr (show 0 < t from ht)]
    convert (hc.2 s hp.le).congr_of_eventuallyEq he using 1
    simp only [broadCurvatureScale,broadProfile,broadVelocity,joinZero,if_neg (not_le.mpr hp)]
    simp only [div_eq_mul_inv,inv_pow]; ring

theorem broad_normalized_fourth {b s : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hs : s ≠ 0) :
    iteratedDeriv 4 (broadProfile b) s/broadVelocity b s =
      -broadCurvatureScale b s*f'' b (broadProfile b s)*broadVelocity b s+
        (broadCurvatureScale b s)^2*f' b (broadProfile b s)*
          (f b (broadProfile b s)/broadVelocity b s) := by
  rw [broad_profile_fourth_formula hb₀ hbhalf hs]
  field_simp [(broad_profile_range (s:=s) hb₀ hbhalf).2.2.ne'] <;> ring

theorem sharp_velocity_on_stencil {b P x y L : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hP : 0 ≤ P) (hbound : ∀ s, |broadAcceleration b s| ≤ P*broadVelocity b s)
    (hL : |y-x| ≤ L) :
    broadVelocity b y ≤ Real.exp (P*L)*broadVelocity b x := by
  exact (broad_velocity_transfer_of_bound hb₀ hbhalf hP hbound).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL hP))
      (broad_profile_range (s:=x) hb₀ hbhalf).2.2.le)

theorem sharp_corrected_taylor_lower {b P Gamma x y : ℝ}
    (hb₀ : 0 < b) (hbhalf : b < 1/2) (hP : 0 ≤ P) (hGamma : 0 ≤ Gamma)
    (hcurv : ∀ s, |broadAcceleration b s| ≤ P*broadVelocity b s)
    (hfourth : ∀ s, s ≠ 0 → -Gamma*broadVelocity b s ≤ iteratedDeriv 4 (broadProfile b) s) :
    -(Gamma*Real.exp (P*|y-x|)*broadVelocity b x)*(y-x)^4/24 ≤
      correctedBroad b y-(correctedBroad b x+(y-x)*correctedBroadV b x+
        (y-x)^2*correctedBroadA b x/2+(y-x)^3*correctedBroadT b x/6) := by
  have hc := corrected_broad_calculus hb₀ hbhalf
  apply third_lower_taylor (fun t => (hc t).1) (fun t => (hc t).2.1) (fun t => (hc t).2.2)
  intro u hu v hv huv
  apply continuous_derivative_lower_except_zero
    (corrected_broad_third_continuous hb₀ hbhalf).continuousOn
    (fun t _ ht => (corrected_broad_third_derivative hb₀ hbhalf ht).differentiableAt)
    (a:=min x y) (b:=max x y) (x:=u) (y:=v)
  · intro t ht ht₀
    rw [(corrected_broad_third_derivative hb₀ hbhalf ht₀).deriv]
    have hvel := sharp_velocity_on_stencil hb₀ hbhalf hP hcurv
      (distance_from_endpoint (x:=x) (y:=y) (show t ∈ Set.uIcc x y from ⟨ht.1.le,ht.2.le⟩))
    have h := mul_le_mul_of_nonneg_left hvel hGamma
    linarith [hfourth t ht₀]
  · exact hu
  · exact hv
  · exact huv

theorem sharp_profile_centered_lower {b P Gamma s q : ℝ}
    (hb₀ : 0 < b) (hbhalf : b < 1/2) (hP : 0 ≤ P) (hGamma : 0 ≤ Gamma)
    (hcurv : ∀ s, |broadAcceleration b s| ≤ P*broadVelocity b s)
    (hfourth : ∀ s, s ≠ 0 → -Gamma*broadVelocity b s ≤ iteratedDeriv 4 (broadProfile b) s)
    (hq : 0 ≤ q) :
    -(Gamma*Real.exp (P*q)*broadVelocity b s)*q^4/12 ≤
      broadProfile b (s-q)-2*broadProfile b s+broadProfile b (s+q)-q^2*broadAcceleration b s := by
  have hm := sharp_corrected_taylor_lower (x:=s) (y:=s-q) hb₀ hbhalf hP hGamma hcurv hfourth
  have hp := sharp_corrected_taylor_lower (x:=s) (y:=s+q) hb₀ hbhalf hP hGamma hcurv hfourth
  rw [show s-q-s = -q by ring,abs_neg,abs_of_nonneg hq] at hm
  rw [show s+q-s = q by ring,abs_of_nonneg hq] at hp
  have hsing := mul_nonneg (broad_jump_matching hb₀ hbhalf).1.le (jumpCubic_remainder s q hq)
  rw [corrected_broad_identity,corrected_broad_identity,
    corrected_broad_acceleration_identity] at hm hp
  nlinarith

theorem sharp_profile_ray_error {b P Gamma s d lambda : ℝ}
    (hb₀ : 0 < b) (hbhalf : b < 1/2) (hP : 0 ≤ P) (hGamma : 0 ≤ Gamma)
    (hcurv : ∀ s, |broadAcceleration b s| ≤ P*broadVelocity b s)
    (hfourth : ∀ s, s ≠ 0 → -Gamma*broadVelocity b s ≤ iteratedDeriv 4 (broadProfile b) s)
    (hd : 0 < d) (hlambda : 0 ≤ lambda) :
    -(lambda^4*Gamma/(12*d)*Real.exp (P*lambda/Real.sqrt d)*broadVelocity b s) ≤
      d*(broadProfile b (s-lambda/Real.sqrt d)-2*broadProfile b s+
        broadProfile b (s+lambda/Real.sqrt d))-lambda^2*broadAcceleration b s := by
  let q := lambda/Real.sqrt d
  have hq₂ : q^2 = lambda^2/d := by dsimp [q]; rw [div_pow,Real.sq_sqrt hd.le]
  have he : d*q^2 = lambda^2 := by rw [hq₂]; field_simp
  have h := mul_le_mul_of_nonneg_left
    (sharp_profile_centered_lower (s:=s) hb₀ hbhalf hP hGamma hcurv hfourth
      (div_nonneg hlambda (Real.sqrt_nonneg d))) hd.le
  have hc := scaled_fourth_coefficient (K:=Gamma*Real.exp (P*q)*broadVelocity b s) hd.ne' hq₂
  have hex : P*q = P*lambda/Real.sqrt d := by dsimp [q]; ring
  rw [← hex]
  have hcoef : lambda^4*Gamma/(12*d)*Real.exp (P*q)*broadVelocity b s =
      d*(Gamma*Real.exp (P*q)*broadVelocity b s)*q^4/12 := by rw [hc]; ring
  rw [hcoef]
  change -(d*(Gamma*Real.exp (P*q)*broadVelocity b s)*q^4/12) ≤
    d*(broadProfile b (s-q)-2*broadProfile b s+broadProfile b (s+q))-
      lambda^2*broadAcceleration b s
  nlinarith [congrArg (fun z => z*broadAcceleration b s) he]

theorem sharp_profile_second_order {b P Theta x y : ℝ}
    (hb₀ : 0 < b) (hbhalf : b < 1/2) (hP : 0 ≤ P) (hTheta : 0 ≤ Theta)
    (hcurv : ∀ s, |broadAcceleration b s| ≤ P*broadVelocity b s)
    (hthird : ∀ s, s ≠ 0 → |broadCurvatureScale b s*f' b (broadProfile b s)| ≤ Theta) :
    |broadProfile b y-(broadProfile b x+(y-x)*broadVelocity b x+
      (y-x)^2*broadAcceleration b x/2)| ≤
      Theta*Real.exp (P*|y-x|)*broadVelocity b x*|y-x|^3/6 := by
  have hcA : Continuous (broadAcceleration b) := by
    have hc : Continuous (correctedBroadA b) := continuous_iff_continuousAt.mpr
      (fun s => (corrected_broad_calculus hb₀ hbhalf s).2.2.continuousAt)
    have he : broadAcceleration b = fun s => correctedBroadA b s+broadJump b*max 0 s := by
      funext s; rw [corrected_broad_acceleration_identity]; ring
    rw [he]
    exact hc.add (continuous_const.mul (continuous_const.max continuous_id))
  apply lipschitz_second_taylor (fun t => (broad_profile_calculus hb₀ hbhalf t).1)
    (fun t => (broad_profile_calculus hb₀ hbhalf t).2)
  intro t ht
  apply continuous_derivative_bound_except_zero
    hcA.continuousOn
    (fun s _ hs => (broad_acceleration_derivative_off_zero hb₀ hbhalf hs).differentiableAt)
    (a:=min x y) (b:=max x y)
  · intro s hs hs₀
    rw [(broad_acceleration_derivative_off_zero hb₀ hbhalf hs₀).deriv,
      abs_mul,abs_mul,abs_neg,abs_of_pos (broad_profile_range (s:=s) hb₀ hbhalf).2.2]
    have hvel := sharp_velocity_on_stencil hb₀ hbhalf hP hcurv
      (distance_from_endpoint (x:=x) (y:=y) (show s ∈ Set.uIcc x y from ⟨hs.1.le,hs.2.le⟩))
    have h := mul_le_mul (hthird s hs₀) hvel
      (broad_profile_range (s:=s) hb₀ hbhalf).2.2.le hTheta
    simpa [abs_mul,mul_assoc] using h
  · exact ⟨min_le_left _ _,le_max_left _ _⟩
  · exact ht

end
end Pinning.Lattice
