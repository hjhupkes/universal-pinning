import Pinning.BroadJoin
import Pinning.ProfileDerivatives

set_option autoImplicit false
open scoped ContDiff
namespace Pinning.Lattice
noncomputable section

def broadLeft (b s : ℝ) := continuumLow b (-s)
def broadRight (b s : ℝ) := continuumHigh b (s/scaleRatio b)
def broadLeftV (b s : ℝ) := -deriv (continuumLow b) (-s)
def broadRightV (b s : ℝ) := deriv (continuumHigh b) (s/scaleRatio b)/scaleRatio b
def broadLeftA (b s : ℝ) := -f b (broadLeft b s)
def broadRightA (b s : ℝ) := -f b (broadRight b s)/(scaleRatio b)^2
def broadProfile (b : ℝ) := joinZero (broadLeft b) (broadRight b)
def broadVelocity (b : ℝ) := joinZero (broadLeftV b) (broadRightV b)
def broadAcceleration (b : ℝ) := joinZero (broadLeftA b) (broadRightA b)
def broadSlope (b u : ℝ) := if u ≤ b then Real.sqrt (-2*potential b u)
  else Real.sqrt (2*(potential b 1-potential b u))/scaleRatio b

theorem broad_branch_calculus {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    (∀ s, s ≤ 0 → HasDerivAt (broadLeft b) (broadLeftV b s) s ∧
      HasDerivAt (broadLeftV b) (broadLeftA b s) s) ∧
    (∀ s, 0 ≤ s → HasDerivAt (broadRight b) (broadRightV b s) s ∧
      HasDerivAt (broadRightV b) (broadRightA b s) s) := by
  have hb₁ : b < 1 := by linarith
  have hR := scaleRatio_pos hb₀ hbhalf
  constructor
  · intro s hs
    have h := sample_profile_calculus hb₀ hb₁ (Or.inl rfl) (-s) (by linarith)
    constructor
    · convert h.2.1.comp s (hasDerivAt_id s).neg using 1 <;>
        (try funext t) <;> (try dsimp [Function.comp,broadLeft,broadLeftV,id]) <;> ring
    · convert (h.2.2.comp s (hasDerivAt_id s).neg).neg using 1 <;>
        (try funext t) <;> (try dsimp [Function.comp,broadLeftV,broadLeftA,broadLeft,id]) <;> ring
  · intro s hs
    have h := sample_profile_calculus hb₀ hb₁ (Or.inr rfl) (s/scaleRatio b)
      (div_nonneg hs hR.le)
    have hd := (hasDerivAt_id s).div_const (scaleRatio b)
    constructor
    · convert h.2.1.comp s hd using 1 <;>
        (try funext t) <;> (try dsimp [Function.comp,broadRight,broadRightV,id]) <;> ring
    · convert (h.2.2.comp s hd).div_const (scaleRatio b) using 1 <;>
        (try funext t) <;> (try dsimp [Function.comp,broadRightV,broadRightA,broadRight,id]) <;> ring

theorem broad_matching {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    broadLeft b 0 = b ∧ broadRight b 0 = b ∧
      broadLeftV b 0 = broadRightV b 0 ∧
      broadLeftA b 0 = 0 ∧ broadRightA b 0 = 0 := by
  have hb₁ : b < 1 := by linarith
  have hl := (continuumLow_properties hb₀ hb₁).1
  have hr := (continuumHigh_properties hb₀ hb₁).1
  have hvl := continuumLow_slope hb₀ hb₁ (show (0:ℝ) ≤ 0 from le_rfl)
  have hvr := continuumHigh_slope hb₀ hb₁ (show (0:ℝ) ≤ 0 from le_rfl)
  have hmatch := broad_slope_matching hb₀ hbhalf
  simp only [hl,hr] at hvl hvr
  refine ⟨by simpa [broadLeft] using hl,by simpa [broadRight] using hr,?_,?_,?_⟩
  · simpa [broadLeftV,broadRightV,hvl,hvr] using hmatch.symm
  · simp [broadLeftA,broadLeft,hl,f]
  · simp [broadRightA,broadRight,hr,f]

theorem broad_profile_calculus {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) (s : ℝ) :
    HasDerivAt (broadProfile b) (broadVelocity b s) s ∧
      HasDerivAt (broadVelocity b) (broadAcceleration b s) s := by
  have hc := broad_branch_calculus hb₀ hbhalf
  have hm := broad_matching hb₀ hbhalf
  constructor
  · exact joinZero_hasDerivAt (fun t ht => (hc.1 t ht).1)
      (fun t ht => (hc.2 t ht).1) (hm.1.trans hm.2.1.symm) hm.2.2.1 s
  · exact joinZero_hasDerivAt (fun t ht => (hc.1 t ht).2)
      (fun t ht => (hc.2 t ht).2) hm.2.2.1 (hm.2.2.2.1.trans hm.2.2.2.2.symm) s

theorem broad_profile_C2 {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    ContDiff ℝ 2 (broadProfile b) := by
  have hcal := broad_profile_calculus hb₀ hbhalf
  have hφ : Continuous (broadProfile b) := continuous_iff_continuousAt.mpr
    (fun s => (hcal s).1.continuousAt)
  have hd : deriv (broadProfile b) = broadVelocity b := funext (fun s => (hcal s).1.deriv)
  have hdd : deriv (broadVelocity b) = broadAcceleration b := funext (fun s => (hcal s).2.deriv)
  have hf : Continuous (fun s => -f b (broadProfile b s)) :=
    continuous_iff_continuousAt.mpr (fun s =>
      (((derivative_f b (broadProfile b s)).continuousAt.comp hφ.continuousAt).neg))
  have ha : Continuous (broadAcceleration b) := by
    have hm := broad_matching hb₀ hbhalf
    apply joinZero_continuous
    · apply hf.continuousOn.congr
      intro s hs
      simp [broadLeftA,broadProfile,joinZero,show s ≤ 0 from hs]
    · apply (hf.div_const ((scaleRatio b)^2)).continuousOn.congr
      intro s hs
      change 0 ≤ s at hs
      by_cases hz : s = 0
      · subst s
        simp [broadRightA,broadProfile,joinZero,hm.1,hm.2.1,f]
      · simp [broadRightA,broadProfile,joinZero,show ¬s ≤ 0 by intro h; exact hz (le_antisymm h hs)]
    · exact hm.2.2.2.1.trans hm.2.2.2.2.symm
  have hv : ContDiff ℝ 1 (broadVelocity b) := contDiff_one_iff_deriv.mpr
    ⟨fun s => (hcal s).2.differentiableAt,by rw [hdd]; exact ha⟩
  change ContDiff ℝ (1+1) (broadProfile b)
  apply contDiff_succ_iff_deriv.mpr
  exact ⟨fun s => (hcal s).1.differentiableAt,by simp,by rw [hd]; exact hv⟩

theorem broad_profile_range {b s : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    0 < broadProfile b s ∧ broadProfile b s < 1 ∧ 0 < broadVelocity b s := by
  have hb₁ : b < 1 := by linarith
  have hR := scaleRatio_pos hb₀ hbhalf
  by_cases hs : s ≤ 0
  · have h := (continuumLow_properties hb₀ hb₁).2.2.1 (-s) (by linarith)
    simpa [broadProfile,broadVelocity,joinZero,hs,broadLeft,broadLeftV] using
      And.intro h.1 (And.intro h.2.1 (neg_pos.mpr h.2.2.1))
  · have h := (continuumHigh_properties hb₀ hb₁).2.2.1 (s/scaleRatio b)
      (div_nonneg (by linarith) hR.le)
    simpa [broadProfile,broadVelocity,joinZero,hs,broadRight,broadRightV] using
      And.intro h.1 (And.intro h.2.1 (div_pos h.2.2.1 hR))

theorem broad_profile_strictMono {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    StrictMono (broadProfile b) := by
  apply strictMono_of_deriv_pos
  intro s
  rw [(broad_profile_calculus hb₀ hbhalf s).1.deriv]
  exact (broad_profile_range hb₀ hbhalf).2.2

theorem broad_profile_initial {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    broadProfile b 0 = b := by
  simpa [broadProfile,joinZero] using (broad_matching hb₀ hbhalf).1

theorem broad_profile_curvature {b s : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    deriv (deriv (broadProfile b)) s =
      if s ≤ 0 then -f b (broadProfile b s)
      else -f b (broadProfile b s)/(scaleRatio b)^2 := by
  have hd : deriv (broadProfile b) = broadVelocity b :=
    funext (fun t => (broad_profile_calculus hb₀ hbhalf t).1.deriv)
  rw [hd,(broad_profile_calculus hb₀ hbhalf s).2.deriv]
  by_cases hs : s ≤ 0 <;>
    simp [broadAcceleration,broadLeftA,broadRightA,broadProfile,joinZero,hs]

theorem broad_profile_two_scales {b lambda s : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hlambda : 1 ≤ lambda) (hlambdaR : lambda ≤ scaleRatio b) :
    0 ≤ lambda^2*deriv (deriv (broadProfile b)) s+f b (broadProfile b s) := by
  have hr := broad_profile_range (s:=s) hb₀ hbhalf
  have hmono := broad_profile_strictMono hb₀ hbhalf
  have hz := broad_profile_initial hb₀ hbhalf
  rw [broad_profile_curvature hb₀ hbhalf]
  by_cases hs : s ≤ 0
  · rw [if_pos hs]
    exact two_scale_low hr.1.le (by simpa [hz] using hmono.monotone hs) hr.2.1.le hlambda
  · rw [if_neg hs]
    apply two_scale_high hr.1.le hr.2.1.le
      (by simpa [hz] using hmono.monotone (le_of_not_ge hs))
      (scaleRatio_pos hb₀ hbhalf) (by linarith) hlambdaR

theorem broad_profile_slope_ODE {b s : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    deriv (broadProfile b) s = broadSlope b (broadProfile b s) := by
  have hb₁ : b < 1 := by linarith
  have hm := broad_profile_strictMono hb₀ hbhalf
  have hz := broad_profile_initial hb₀ hbhalf
  rw [(broad_profile_calculus hb₀ hbhalf s).1.deriv]
  by_cases hs : s ≤ 0
  · have hu : broadProfile b s ≤ b := by simpa [hz] using hm.monotone hs
    rw [broadSlope,if_pos hu]
    simp only [broadVelocity,broadProfile,joinZero,if_pos hs,broadLeftV,broadLeft]
    rw [continuumLow_slope hb₀ hb₁ (by linarith),neg_neg]
  · have hu : b < broadProfile b s := by
      simpa [hz] using hm (lt_of_not_ge hs)
    rw [broadSlope,if_neg (not_le.mpr hu)]
    simp only [broadVelocity,broadProfile,joinZero,if_neg hs,broadRightV,broadRight]
    rw [continuumHigh_slope hb₀ hb₁
      (div_nonneg (by linarith) (scaleRatio_pos hb₀ hbhalf).le)]

theorem broad_profile_limits {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    Filter.Tendsto (broadProfile b) Filter.atBot (nhds 0) ∧
      Filter.Tendsto (broadProfile b) Filter.atTop (nhds 1) := by
  have hb₁ : b < 1 := by linarith
  constructor
  · have h := (continuumLow_properties hb₀ hb₁).2.2.2.1.comp Filter.tendsto_neg_atBot_atTop
    apply h.congr'
    filter_upwards [Filter.eventually_le_atBot (0:ℝ)] with s hs
    simp [broadProfile,joinZero,broadLeft,hs]
  · have hR := scaleRatio_pos hb₀ hbhalf
    have ht : Filter.Tendsto (fun s : ℝ => s/scaleRatio b) Filter.atTop Filter.atTop := by
      simpa [div_eq_mul_inv,mul_comm] using
        Filter.Tendsto.const_mul_atTop (inv_pos.mpr hR) Filter.tendsto_id
    have h := (continuumHigh_properties hb₀ hb₁).2.2.2.1.comp ht
    apply h.congr'
    filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with s hs
    simp [broadProfile,joinZero,broadRight,not_le.mpr hs]

theorem broad_profile_value_sides {b s : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    (broadProfile b s ≤ b ↔ s ≤ 0) ∧ (b ≤ broadProfile b s ↔ 0 ≤ s) := by
  have hm := broad_profile_strictMono hb₀ hbhalf
  have hz := broad_profile_initial hb₀ hbhalf
  constructor
  · simpa [hz] using (hm.le_iff_le (a:=s) (b:=0))
  · simpa [hz] using (hm.le_iff_le (a:=0) (b:=s))

end
end Pinning.Lattice
