import Pinning.LipschitzTaylor
import Pinning.CorrectedLipschitz

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem broadK_nonneg {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) : 0 ≤ broadK b := by
  have hden : 0 < 1-b := by linarith
  have hh : 0 ≤ broadH b := (div_nonneg (sq_nonneg b) hden.le).trans (le_max_left _ _)
  unfold broadK; linarith

theorem distance_from_endpoint {x y t : ℝ} (ht : t ∈ Set.uIcc x y) : |t-x| ≤ |y-x| := by
  rcases le_total x y with hxy | hyx
  · rw [Set.uIcc_of_le hxy] at ht
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1),abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith [ht.2]
  · rw [Set.uIcc_of_ge hyx] at ht
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2),abs_of_nonpos (sub_nonpos.mpr hyx)]
    linarith [ht.1]

theorem corrected_broad_taylor_remainder {b x y : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    |correctedBroad b y-(correctedBroad b x+(y-x)*correctedBroadV b x+
      (y-x)^2*correctedBroadA b x/2+(y-x)^3*correctedBroadT b x/6)| ≤
      broadK b*Real.exp (broadM b*|y-x|)*weight (broadProfile b x)*|y-x|^4/24 := by
  have hc := corrected_broad_calculus hb₀ hbhalf
  apply lipschitz_third_taylor (fun t => (hc t).1) (fun t => (hc t).2.1) (fun t => (hc t).2.2)
  intro t ht
  have hdist := distance_from_endpoint ht
  have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist
    (broad_constants_pos hb₀ hbhalf).1.le)
  have hu := broad_profile_range (s:=x) hb₀ hbhalf
  have hco := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hex (broadK_nonneg hb₀ hbhalf))
    (weight_nonneg hu.1.le hu.2.1.le)
  exact (corrected_broad_third_weighted_lipschitz hb₀ hbhalf).trans
    (mul_le_mul_of_nonneg_right hco (abs_nonneg _))

theorem corrected_broad_centered_remainder {b s q : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hq : 0 < q) :
    |(correctedBroad b (s-q)-2*correctedBroad b s+correctedBroad b (s+q))/q^2-
      correctedBroadA b s| ≤
      broadK b*Real.exp (broadM b*q)*weight (broadProfile b s)*q^2/12 := by
  have hm := corrected_broad_taylor_remainder (x:=s) (y:=s-q) hb₀ hbhalf
  have hp := corrected_broad_taylor_remainder (x:=s) (y:=s+q) hb₀ hbhalf
  rw [show s-q-s = -q by ring,abs_neg,abs_of_pos hq] at hm
  rw [show s+q-s = q by ring,abs_of_pos hq] at hp
  apply centered_fourth_remainder (p:=correctedBroadV b s) (p₃:=correctedBroadT b s) hq
  · convert hm using 1 <;> congr 1 <;> ring
  · exact hp

theorem corrected_broad_acceleration_identity (b s : ℝ) :
    correctedBroadA b s = broadAcceleration b s-broadJump b*max 0 s := by
  by_cases hs : s ≤ 0
  · simp [correctedBroadA,broadAcceleration,joinZero,hs,max_eq_left hs]
  · simp [correctedBroadA,broadAcceleration,joinZero,hs,max_eq_right (le_of_not_ge hs)]

theorem broad_profile_centered_lower {b s q : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hq : 0 ≤ q) :
    -(broadK b*Real.exp (broadM b*q)*weight (broadProfile b s)*q^4/12) ≤
      broadProfile b (s-q)-2*broadProfile b s+broadProfile b (s+q)-q^2*broadAcceleration b s := by
  rcases eq_or_lt_of_le hq with hzero | hpos
  · subst q; simp; ring_nf; norm_num
  have hbnd := (abs_le.mp (corrected_broad_centered_remainder (s:=s) hb₀ hbhalf hpos)).1
  have hq₂ : q^2 ≠ 0 := ne_of_gt (sq_pos_of_pos hpos)
  have he : ((correctedBroad b (s-q)-2*correctedBroad b s+correctedBroad b (s+q))/q^2-
      correctedBroadA b s)*q^2 = correctedBroad b (s-q)-2*correctedBroad b s+
      correctedBroad b (s+q)-q^2*correctedBroadA b s := by field_simp
  have h := mul_le_mul_of_nonneg_right hbnd (sq_nonneg q)
  rw [he] at h
  have hsing := mul_nonneg (broad_jump_matching hb₀ hbhalf).1.le (jumpCubic_remainder s q hq)
  rw [corrected_broad_identity,corrected_broad_identity,corrected_broad_identity,
    corrected_broad_acceleration_identity] at h
  nlinarith

theorem broad_profile_ray_error {b s d lambda : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hd : 0 < d) (hlambda : 0 ≤ lambda) (hq : lambda/Real.sqrt d ≤ 1) :
    -(lambda^4*broadK b*Real.exp (broadM b)/(12*d)*weight (broadProfile b s)) ≤
      d*(broadProfile b (s-lambda/Real.sqrt d)-2*broadProfile b s+
        broadProfile b (s+lambda/Real.sqrt d))-
      lambda^2*deriv (deriv (broadProfile b)) s := by
  let q := lambda/Real.sqrt d
  have hq₀ : 0 ≤ q := div_nonneg hlambda (Real.sqrt_nonneg _)
  have hq₂ : q^2 = lambda^2/d := by
    dsimp [q]; rw [div_pow,Real.sq_sqrt hd.le]
  have hdq : d*q^2 = lambda^2 := by rw [hq₂]; field_simp
  have hraw := broad_profile_centered_lower (s:=s) hb₀ hbhalf hq₀
  have hu := broad_profile_range (s:=s) hb₀ hbhalf
  have hw := weight_nonneg hu.1.le hu.2.1.le
  have hex := Real.exp_le_exp.mpr (show broadM b*q ≤ broadM b by
    nlinarith [(broad_constants_pos hb₀ hbhalf).1])
  let K := broadK b*Real.exp (broadM b)*weight (broadProfile b s)
  have hK : broadK b*Real.exp (broadM b*q)*weight (broadProfile b s) ≤ K :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex (broadK_nonneg hb₀ hbhalf)) hw
  have hraw' : -(K*q^4/12) ≤ broadProfile b (s-q)-2*broadProfile b s+
      broadProfile b (s+q)-q^2*broadAcceleration b s := by
    have hm := mul_le_mul_of_nonneg_right hK (pow_nonneg hq₀ 4)
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hraw' hd.le
  have hcoef := scaled_fourth_coefficient (K:=K) hd.ne' hq₂
  have ha : deriv (deriv (broadProfile b)) s = broadAcceleration b s := by
    have he : deriv (broadProfile b) = broadVelocity b :=
      funext (fun t => (broad_profile_calculus hb₀ hbhalf t).1.deriv)
    rw [he,(broad_profile_calculus hb₀ hbhalf s).2.deriv]
  rw [ha]
  have hcoeff : lambda^4*broadK b*Real.exp (broadM b)/(12*d)*weight (broadProfile b s) =
      lambda^4*K/(12*d) := by dsimp [K]; ring
  rw [hcoeff,← hcoef]
  change -(d*K*q^4/12) ≤ d*(broadProfile b (s-q)-2*broadProfile b s+
    broadProfile b (s+q))-lambda^2*broadAcceleration b s
  nlinarith [congrArg (fun z => z*broadAcceleration b s) hdq]

end
end Pinning.Lattice
