import Pinning.SharpPolynomialData
import Pinning.SharpSlopeBounds
import Pinning.SharpPropagation

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem sharp_parameter_R {b : ℝ} (hb0 : 33/100 ≤ b) (hb1 : b ≤ 3731/10000) :
    2 < scaleRatio b := by
  apply (ratio_above_two_iff (by linarith) (by linarith)).mpr
  have h := thresholdQ_strictAnti.antitoneOn (show b ∈ Set.Icc 0 (1/2) by constructor <;> linarith)
    (show (3731/10000:ℝ) ∈ Set.Icc 0 (1/2) by norm_num) hb1
  have hq : 0 < thresholdQ (3731/10000) := by norm_num [thresholdQ]
  linarith

theorem sharp_uniform_M {b : ℝ} (hb0 : 33/100 ≤ b) (hb1 : b ≤ 3731/10000) :
    broadM b ≤ 11/10 := by
  have hb₀ : 0 < b := by linarith
  have hbhalf : b < 1/2 := by linarith
  have hRp := scaleRatio_pos hb₀ hbhalf
  have hTwo : 0 < 2-b := by linarith
  let t : ℝ := (b-33/100)/(431/10000)
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have he : (33/100:ℝ)+(431/10000)*t = b := by dsimp [t]; ring
  have hnum := highM_polynomial_positive ht ht1
  rw [he] at hnum
  have hid : highMSquaredNumerator b =
      b*(2-b)*((121/100)*b^2*(scaleRatio b)^2-(1-b)) := by
    unfold highMSquaredNumerator
    rw [ratio_squared hb₀ hbhalf]
    field_simp [(mul_pos (pow_pos hb₀ 3) hTwo).ne'] <;> ring
  have hsquared : 0 ≤ (121/100)*b^2*(scaleRatio b)^2-(1-b) := by
    rw [hid] at hnum
    exact nonneg_of_mul_nonneg_right hnum (mul_pos hb₀ hTwo)
  unfold broadM
  apply max_le
  · apply (div_le_iff₀ (show 0 < 1-b by linarith)).mpr
    have hq := Real.sq_sqrt hb₀.le
    have hn := Real.sqrt_nonneg b
    have hdiff := mul_nonneg (show 0 ≤ 1-b-5/8 by linarith)
      (show 0 ≤ 1-b+5/8 by linarith)
    nlinarith
  · apply (div_le_iff₀ (mul_pos hb₀ hRp)).mpr
    have hq := Real.sq_sqrt (show 0 ≤ 1-b by linarith)
    have hn := Real.sqrt_nonneg (1-b)
    have hp : 0 ≤ (11/10)*(b*scaleRatio b) := by positivity
    have heq : ((11/10)*(b*scaleRatio b))^2 = (121/100)*b^2*(scaleRatio b)^2 := by ring
    nlinarith

theorem sharp_low_Gamma_polynomial {b u : ℝ} (hb0 : 33/100 ≤ b) (hb1 : b ≤ 3731/10000)
    (hu0 : 0 ≤ u) (hub : u ≤ b) :
    -(1/5)*Real.sqrt (qLow b u) ≤ lowGammaNumerator b u := by
  have hb₀ : 0 < b := by linarith
  have hx0 : 0 ≤ u/b := div_nonneg hu0 hb₀.le
  have hx1 : u/b ≤ 1 := (div_le_one hb₀).mpr hub
  obtain ⟨k,hk,hkq,hkN⟩ := lowGamma_polynomial_cover hb0 hb1 hx0 hx1
  have he : b*(u/b) = u := by field_simp
  rw [he] at hkq hkN
  have hq₀ : 0 ≤ qLow b u := (sq_nonneg k).trans hkq
  have hsq := Real.sq_sqrt hq₀
  have hq := Real.sqrt_nonneg (qLow b u)
  have hkl : k ≤ Real.sqrt (qLow b u) := by nlinarith
  linarith

theorem sharp_low_fourth {b s : ℝ} (hb0 : 33/100 ≤ b) (hb1 : b ≤ 3731/10000)
    (hs : s < 0) :
    -(1/5)*broadVelocity b s ≤ iteratedDeriv 4 (broadProfile b) s := by
  have hb₀ : 0 < b := by linarith
  have hbhalf : b < 1/2 := by linarith
  let u := broadProfile b s
  let v := broadVelocity b s
  have hu := broad_profile_range (s:=s) hb₀ hbhalf
  have hu0 : u ≠ 0 := hu.1.ne'
  have hub : u ≤ b := (broad_profile_value_sides hb₀ hbhalf).1.mpr hs.le
  have hTwo : 0 < 2-b := by linarith
  have hq₀ : 0 < qLow b u := (by positivity : 0 < b*(2-b)/6).trans_le
    (qLow_bounds hb₀.le (by linarith) hu.1.le hub).1
  have hq := Real.sqrt_pos.mpr hq₀
  have hv : v = u*Real.sqrt (qLow b u) := by
    dsimp [v,u]
    rw [broad_velocity_equals_slope hb₀ hbhalf,broadSlope,if_pos hub,
      broad_low_slope_factor hu.1.le]
  have hf := broad_normalized_fourth hb₀ hbhalf hs.ne
  have hformula : iteratedDeriv 4 (broadProfile b) s/v = lowGammaNumerator b u/Real.sqrt (qLow b u) := by
    change _/v = _
    rw [hf]
    change -broadCurvatureScale b s*f'' b u*v+(broadCurvatureScale b s)^2*f' b u*(f b u/v) = _
    rw [show broadCurvatureScale b s = 1 by simp [broadCurvatureScale,hs.le],hv]
    simp only [one_mul,one_pow]
    have hfdiv : f b u/(u*Real.sqrt (qLow b u)) = (1-u)*(u-b)/Real.sqrt (qLow b u) := by
      unfold f; field_simp [hu0,hq.ne'] <;> ring
    rw [hfdiv]
    apply (eq_div_iff hq.ne').mpr
    calc
      _ = -f'' b u*u*(Real.sqrt (qLow b u))^2+f' b u*(1-u)*(u-b) := by
        field_simp [hq.ne'] <;> ring
      _ = lowGammaNumerator b u := by
        rw [Real.sq_sqrt hq₀.le]
        rfl
  have hN := sharp_low_Gamma_polynomial hb0 hb1 hu.1.le hub
  have hnorm : -(1/5) ≤ iteratedDeriv 4 (broadProfile b) s/v := by
    rw [hformula]
    exact (le_div_iff₀ hq).mpr hN
  exact (le_div_iff₀ hu.2.2).mp hnorm

theorem sharp_high_fourth {b s : ℝ} (hb0 : 33/100 ≤ b) (hb1 : b ≤ 3731/10000)
    (hs : 0 < s) :
    -(1/5)*broadVelocity b s ≤ iteratedDeriv 4 (broadProfile b) s := by
  have hb₀ : 0 < b := by linarith
  have hbhalf : b < 1/2 := by linarith
  have hR := (sharp_parameter_R hb0 hb1).le
  have hRp := scaleRatio_pos hb₀ hbhalf
  let u := broadProfile b s
  let v := broadVelocity b s
  let c := broadCurvatureScale b s
  have hu := broad_profile_range (s:=s) hb₀ hbhalf
  have hub : b < u := by
    have h := broad_profile_strictMono hb₀ hbhalf hs
    simpa [u,broad_profile_initial hb₀ hbhalf] using h
  have hc : c = (scaleRatio b)⁻¹^2 := by simp [c,broadCurvatureScale,not_le.mpr hs]
  have hi : 0 ≤ (scaleRatio b)⁻¹ := inv_nonneg.mpr hRp.le
  have hi₂ : (scaleRatio b)⁻¹ ≤ 1/2 := by
    have h := (inv_le_inv₀ hRp (by norm_num : (0:ℝ) < 2)).mpr hR
    norm_num at h; exact h
  have hc₀ : 0 ≤ c := by rw [hc]; positivity
  have hc₁ : c ≤ 1/4 := by rw [hc]; nlinarith
  have hroot : Real.sqrt (1-b) ≤ 1 := by
    have h := Real.sq_sqrt (show 0 ≤ 1-b by linarith)
    have hn := Real.sqrt_nonneg (1-b)
    nlinarith
  have hv : v ≤ 67/200 := by
    have h := (high_slope_bounds hb₀.le (by linarith) hub.le hu.2.1.le hRp).2
    have he : v = Real.sqrt (2*(potential b 1-potential b u))/scaleRatio b := by
      dsimp [v,u]
      rw [broad_velocity_equals_slope hb₀ hbhalf,broadSlope,if_neg (not_le.mpr hub)]
    rw [← he] at h
    have hnum := mul_le_mul_of_nonneg_right hroot (show 0 ≤ 1-u by linarith [hu.2.1])
    have hdiv := (div_le_div_of_nonneg_left (show 0 ≤ 1-u by linarith [hu.2.1])
      (by norm_num : (0:ℝ) < 2) hR)
    have hnum' : Real.sqrt (1-b)*(1-u)/scaleRatio b ≤ (1-u)/scaleRatio b := by
      simpa only [one_mul] using div_le_div_of_nonneg_right hnum hRp.le
    have hbound := hnum'.trans hdiv
    linarith
  have hfpp : f'' b u ≤ 17/25 := by unfold f''; linarith
  have hfirst : c*f'' b u*v ≤ 1139/20000 := by
    have h₁ := mul_le_mul_of_nonneg_left hfpp hc₀
    have h₂ : c*(17/25) ≤ 17/100 := by linarith
    have h₃ := mul_le_mul_of_nonneg_right (h₁.trans h₂) hu.2.2.le
    nlinarith
  have hfp : |c*f' b u| ≤ 1/4 := by
    rw [abs_mul,abs_of_nonneg hc₀]
    have h := mul_le_mul hc₁
      (derivative_bounds hb₀.le (by linarith) hu.1.le hu.2.1.le).1
      (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)
    simpa using h
  have hfov : |c*f b u/v| ≤ 1/2 := by
    have h := (broad_scalar_endpoint_derivative_bound hb₀ hbhalf hu.1 hu.2.1).2 hub.le
    rw [(broad_scalar_slope_derivative hb₀ hbhalf hu.1 hu.2.1 hub.ne').deriv] at h
    have he : -broadScalarScale b u*f b u/broadSlope b u = -(c*f b u/v) := by
      rw [← broad_velocity_equals_slope hb₀ hbhalf,broad_scalar_scale_on_profile hb₀ hbhalf]
      dsimp [u,v,c]; ring
    rw [he,abs_neg] at h
    have hh : Real.sqrt (1-b)/scaleRatio b ≤ 1/2 := by
      apply (div_le_iff₀ hRp).mpr; nlinarith
    exact h.trans hh
  have hsecond : -(1/8) ≤ c^2*f' b u*(f b u/v) := by
    have h := mul_le_mul hfp hfov (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)
    have he : c^2*f' b u*(f b u/v) = (c*f' b u)*(c*f b u/v) := by ring
    rw [← abs_mul,← he] at h
    have hh := (abs_le.mp h).1
    norm_num at hh; exact hh
  have hn := broad_normalized_fourth hb₀ hbhalf hs.ne'
  change _/v = -c*f'' b u*v+c^2*f' b u*(f b u/v) at hn
  have hnorm : -(1/5) ≤ iteratedDeriv 4 (broadProfile b) s/v := by rw [hn]; linarith
  exact (le_div_iff₀ hu.2.2).mp hnorm

theorem sharp_uniform_profile_constants {b : ℝ} (hb0 : 33/100 ≤ b) (hb1 : b ≤ 3731/10000) :
    SharpProfileBounds b (11/10) (2/3) (1/5) (2/5) := by
  have hb₀ : 0 < b := by linarith
  have hbhalf : b < 1/2 := by linarith
  have hR := (sharp_parameter_R hb0 hb1).le
  refine ⟨?_,?_,?_,?_⟩
  · intro u hu₀ hu₁ _
    exact (broad_slope_weighted hb₀ hbhalf hu₀.le hu₁.le).2.trans
      (mul_le_mul_of_nonneg_right (sharp_uniform_M hb0 hb1) (weight_nonneg hu₀.le hu₁.le))
  · intro u hu₀ hu₁ _
    exact sharp_uniform_P hb₀ (by linarith) hR hu₀ hu₁
  · intro s hs
    rcases lt_or_gt_of_ne hs with hs | hs
    · exact sharp_low_fourth hb0 hb1 hs
    · exact sharp_high_fourth hb0 hb1 hs
  · intro u hu₀ hu₁ _
    exact sharp_uniform_Theta hb₀ (by linarith) hR hu₀ hu₁

end
end Pinning.Lattice
