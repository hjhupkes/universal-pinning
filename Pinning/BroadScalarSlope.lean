import Pinning.BroadPropagation
import Pinning.SharpRemainders

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def broadScalarScale (b u : ℝ) := if u ≤ b then 1 else (scaleRatio b)⁻¹^2

theorem broad_scalar_slope_positive {b u : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hu₀ : 0 < u) (hu₁ : u < 1) : 0 < broadSlope b u :=
  (mul_pos (broad_constants_pos hb₀ hbhalf).2 (weight_pos hu₀ hu₁)).trans_le
    (broad_slope_weighted hb₀ hbhalf hu₀.le hu₁.le).1

theorem broad_scalar_slope_derivative {b u : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hu₀ : 0 < u) (hu₁ : u < 1) (hub : u ≠ b) :
    HasDerivAt (broadSlope b) (-broadScalarScale b u*f b u/broadSlope b u) u := by
  have hp := broad_scalar_slope_positive hb₀ hbhalf hu₀ hu₁
  have hR := scaleRatio_pos hb₀ hbhalf
  rcases lt_or_gt_of_ne hub with hl | hr
  · have hp' : 0 < Real.sqrt (-2*potential b u) := by
      simpa [broadSlope,hl.le] using hp
    have hd := ((derivative_potential b u).const_mul (-2)).sqrt
      (Real.sqrt_pos.mp hp').ne'
    have he : ∀ᶠ t in nhds u, broadSlope b t = Real.sqrt (-2*potential b t) := by
      filter_upwards [Iio_mem_nhds hl] with t ht
      simp [broadSlope,(show t < b from ht).le]
    convert hd.congr_of_eventuallyEq he using 1
    simp only [broadScalarScale,broadSlope,if_pos hl.le]
    field_simp [hp'.ne'] <;> ring
  · have hp' : 0 < Real.sqrt (2*(potential b 1-potential b u)) := by
      have h : 0 < Real.sqrt (2*(potential b 1-potential b u))/scaleRatio b := by
        simpa [broadSlope,not_le.mpr hr] using hp
      exact (div_pos_iff.mp h).resolve_right (by intro h; linarith [h.2]) |>.1
    have hd := (((derivative_potential b u).const_sub (potential b 1)).const_mul 2).sqrt
      (Real.sqrt_pos.mp hp').ne'
    have he : ∀ᶠ t in nhds u, broadSlope b t =
        Real.sqrt (2*(potential b 1-potential b t))/scaleRatio b := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      simp [broadSlope,not_le.mpr (show b < t from ht)]
    convert (hd.div_const (scaleRatio b)).congr_of_eventuallyEq he using 1
    simp only [broadScalarScale,broadSlope,if_neg (not_le.mpr hr)]
    field_simp [hp'.ne',hR.ne'] <;> ring

theorem broad_scalar_scale_on_profile {b s : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    broadScalarScale b (broadProfile b s) = broadCurvatureScale b s := by
  unfold broadScalarScale broadCurvatureScale
  simp only [(broad_profile_value_sides hb₀ hbhalf).1]

theorem broad_velocity_equals_slope {b s : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    broadVelocity b s = broadSlope b (broadProfile b s) := by
  rw [← (broad_profile_calculus hb₀ hbhalf s).1.deriv,broad_profile_slope_ODE hb₀ hbhalf]

theorem broad_curvature_of_scalar_derivative_bound {b P : ℝ} (hb₀ : 0 < b)
    (hbhalf : b < 1/2) (hP : 0 ≤ P)
    (hbound : ∀ u, 0 < u → u < 1 → u ≠ b → |deriv (broadSlope b) u| ≤ P) :
    ∀ s, |broadAcceleration b s| ≤ P*broadVelocity b s := by
  intro s
  by_cases hs : s = 0
  · subst s
    have ha : broadAcceleration b 0 = 0 := by
      simpa [broadAcceleration,joinZero] using (broad_matching hb₀ hbhalf).2.2.2.1
    rw [ha,abs_zero]
    exact mul_nonneg hP (broad_profile_range (s:=0) hb₀ hbhalf).2.2.le
  have hu := broad_profile_range (s:=s) hb₀ hbhalf
  have hub : broadProfile b s ≠ b := by
    intro h
    apply hs
    exact (broad_profile_strictMono hb₀ hbhalf).injective (h.trans (broad_profile_initial hb₀ hbhalf).symm)
  have hd := broad_scalar_slope_derivative hb₀ hbhalf hu.1 hu.2.1 hub
  have hc := hd.comp s (broad_profile_calculus hb₀ hbhalf s).1
  have he : (fun t => broadSlope b (broadProfile b t)) = broadVelocity b :=
    funext (fun t => (broad_velocity_equals_slope hb₀ hbhalf).symm)
  change HasDerivAt (fun t => broadSlope b (broadProfile b t)) _ s at hc
  rw [he] at hc
  have hrel := hc.unique (broad_profile_calculus hb₀ hbhalf s).2
  have hbnd := hbound _ hu.1 hu.2.1 hub
  rw [hd.deriv] at hbnd
  have hmul := mul_le_mul_of_nonneg_right hbnd hu.2.2.le
  rw [← abs_of_pos hu.2.2,← abs_mul,hrel] at hmul
  simpa only [abs_of_pos hu.2.2] using hmul

theorem broad_scalar_derivative_existing_bound {b u : ℝ} (hb₀ : 0 < b)
    (hbhalf : b < 1/2) (hu₀ : 0 < u) (hu₁ : u < 1) (hub : u ≠ b) :
    |deriv (broadSlope b) u| ≤ broadP b := by
  obtain ⟨s,hs⟩ := broad_profile_mem_range hb₀ hbhalf hu₀ hu₁
  have hd := broad_scalar_slope_derivative hb₀ hbhalf hu₀ hu₁ hub
  have he : (fun t => broadSlope b (broadProfile b t)) = broadVelocity b :=
    funext (fun t => (broad_velocity_equals_slope hb₀ hbhalf).symm)
  rw [← hs] at hd
  have hc' := hd.comp s (broad_profile_calculus hb₀ hbhalf s).1
  change HasDerivAt (fun t => broadSlope b (broadProfile b t)) _ s at hc'
  rw [he] at hc'
  have hid := hc'.unique (broad_profile_calculus hb₀ hbhalf s).2
  have hp := (broad_profile_range (s:=s) hb₀ hbhalf).2.2
  have hbnd := broad_profile_relative_curvature (s:=s) hb₀ hbhalf
  rw [← hid,abs_mul,abs_of_pos hp] at hbnd
  rw [← hs,hd.deriv]
  nlinarith

theorem broad_scalar_slope_continuous {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    Continuous (broadSlope b) := by
  have hp : Continuous (potential b) := continuous_iff_continuousAt.mpr
    (fun u => (derivative_potential b u).continuousAt)
  unfold broadSlope
  apply continuous_if_le continuous_id continuous_const
  · exact (Real.continuous_sqrt.comp (continuous_const.mul hp)).continuousOn
  · exact ((Real.continuous_sqrt.comp ((continuous_const.sub hp).const_mul 2)).div_const
      (scaleRatio b)).continuousOn
  · intro u hu
    change u = b at hu
    subst u
    exact (broad_slope_matching hb₀ hbhalf).symm

theorem broad_slope_bound_extends_join {b M : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hbound : ∀ u, 0 < u → u < 1 → u ≠ b → broadSlope b u ≤ M*weight u) :
    ∀ u, 0 < u → u < 1 → broadSlope b u ≤ M*weight u := by
  intro u hu₀ hu₁
  by_cases hub : u = b
  · subst u
    have hp := (broad_scalar_slope_continuous hb₀ hbhalf).continuousAt.tendsto.mono_left
      (show nhdsWithin b (Set.Iio b) ≤ nhds b from nhdsWithin_le_nhds)
    have hw : Continuous (fun u : ℝ => M*weight u) := by unfold weight; fun_prop
    have hq := hw.continuousAt.tendsto.mono_left
      (show nhdsWithin b (Set.Iio b) ≤ nhds b from nhdsWithin_le_nhds)
    apply le_of_tendsto_of_tendsto hp hq
    filter_upwards [self_mem_nhdsWithin,
      (nhdsWithin_le_nhds (s:=Set.Iio b) (a:=b)) (Ioo_mem_nhds hb₀ (show b < 1 by linarith))] with v hv hv'
    exact hbound v hv'.1 hv'.2 (ne_of_lt hv)
  · exact hbound u hu₀ hu₁ hub

end
end Pinning.Lattice
