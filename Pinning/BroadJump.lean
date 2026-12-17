import Pinning.BroadWeights

set_option autoImplicit false
open scoped ContDiff
namespace Pinning.Lattice
noncomputable section

theorem broad_profile_piecewise_smooth {b s : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hs : s ≠ 0) : ContDiffAt ℝ ∞ (broadProfile b) s := by
  have hb₁ : b < 1 := by linarith
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · have hc := (sample_profile_smooth_at hb₀ hb₁ (Or.inl rfl)
      (show 0 ≤ -s by linarith)).comp s contDiffAt_id.neg
    apply hc.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hneg] with t ht
    change t < 0 at ht
    simp [broadProfile,joinZero,broadLeft,ht.le,Function.comp]
  · have hc := (sample_profile_smooth_at hb₀ hb₁ (Or.inr rfl)
      (div_nonneg hpos.le (scaleRatio_pos hb₀ hbhalf).le)).comp s
        (contDiffAt_id.div_const (scaleRatio b))
    apply hc.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hpos] with t ht
    change 0 < t at ht
    simp [broadProfile,joinZero,broadRight,not_le.mpr ht,Function.comp]

theorem broad_profile_third_left {b s : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hs : s < 0) :
    iteratedDeriv 3 (broadProfile b) s =
      -f' b (broadProfile b s)*broadVelocity b s := by
  have hd := ((derivative_f b (broadProfile b s)).comp s
    (broad_profile_calculus hb₀ hbhalf s).1).neg
  have he : ∀ᶠ t in nhds s,
      deriv (deriv (broadProfile b)) t = -f b (broadProfile b t) := by
    filter_upwards [Iio_mem_nhds hs] with t ht
    change t < 0 at ht
    rw [broad_profile_curvature hb₀ hbhalf,if_pos ht.le]
  have h := hd.congr_of_eventuallyEq he
  simpa [show (3:ℕ)=2+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,
    Function.comp,neg_mul] using h.deriv

theorem broad_profile_third_right {b s : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hs : 0 < s) :
    iteratedDeriv 3 (broadProfile b) s =
      (-f' b (broadProfile b s)*broadVelocity b s)/(scaleRatio b)^2 := by
  have hd := (((derivative_f b (broadProfile b s)).comp s
    (broad_profile_calculus hb₀ hbhalf s).1).neg).div_const ((scaleRatio b)^2)
  have he : ∀ᶠ t in nhds s,
      deriv (deriv (broadProfile b)) t = -f b (broadProfile b t)/(scaleRatio b)^2 := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    change 0 < t at ht
    rw [broad_profile_curvature hb₀ hbhalf,if_neg (not_le.mpr ht)]
  have h := hd.congr_of_eventuallyEq he
  simpa [show (3:ℕ)=2+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,
    Function.comp,neg_mul] using h.deriv

theorem broad_profile_third_limits {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    Filter.Tendsto (iteratedDeriv 3 (broadProfile b)) (nhdsWithin 0 (Set.Iio 0))
      (nhds (-f' b b*broadVelocity b 0)) ∧
    Filter.Tendsto (iteratedDeriv 3 (broadProfile b)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((-f' b b*broadVelocity b 0)/(scaleRatio b)^2)) := by
  have hφ := (broad_profile_calculus hb₀ hbhalf 0).1.continuousAt
  have hv := (broad_profile_calculus hb₀ hbhalf 0).2.continuousAt
  have hf := ((derivative_f' b (broadProfile b 0)).continuousAt.comp hφ).neg.mul hv
  change ContinuousAt (fun s => -f' b (broadProfile b s)*broadVelocity b s) 0 at hf
  have ht : Filter.Tendsto (fun s => -f' b (broadProfile b s)*broadVelocity b s)
      (nhds 0) (nhds (-f' b b*broadVelocity b 0)) := by
    have ht₀ := hf.tendsto
    change Filter.Tendsto (fun s => -f' b (broadProfile b s)*broadVelocity b s)
      (nhds 0) (nhds (-f' b (broadProfile b 0)*broadVelocity b 0)) at ht₀
    rw [broad_profile_initial hb₀ hbhalf] at ht₀
    exact ht₀
  constructor
  · have h := ht.mono_left (nhdsWithin_le_nhds (s:=Set.Iio (0:ℝ)))
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (broad_profile_third_left hb₀ hbhalf hs).symm
  · have h := (ht.div_const ((scaleRatio b)^2)).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (broad_profile_third_right hb₀ hbhalf hs).symm

theorem broad_profile_actual_jump {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    ((-f' b b*broadVelocity b 0)/(scaleRatio b)^2)-(-f' b b*broadVelocity b 0) =
      f' b b*broadSlope b b*(1-(scaleRatio b)⁻¹^2) ∧
    0 < f' b b*broadSlope b b*(1-(scaleRatio b)⁻¹^2) := by
  have hv : broadVelocity b 0 = broadSlope b b := by
    rw [← (broad_profile_calculus hb₀ hbhalf 0).1.deriv,
      broad_profile_slope_ODE hb₀ hbhalf,broad_profile_initial hb₀ hbhalf]
  have hR : 1 < scaleRatio b := by
    have he := ratio_squared hb₀ hbhalf
    have hd : 0 < b^3*(2-b) := mul_pos (pow_pos hb₀ 3) (by linarith)
    have hq := div_pos (show 0 < 1-2*b by linarith) hd
    have hpos := scaleRatio_pos hb₀ hbhalf
    nlinarith
  constructor
  · rw [hv]; simp only [div_eq_mul_inv,inv_pow]; ring
  · apply positive_jump hb₀ (by linarith) _ hR
    rw [← hv]
    exact (broad_profile_range (s:=0) hb₀ hbhalf).2.2

end
end Pinning.Lattice
