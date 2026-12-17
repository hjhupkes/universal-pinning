import Pinning.Potential

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def qLow (b u : ℝ) := b-(2/3)*(1+b)*u+u^2/2
def qHigh (b z : ℝ) := 1-b-(2/3)*(2-b)*z+z^2/2
def scaleRatio (b : ℝ) := Real.sqrt (1+(1-2*b)/(b^3*(2-b)))

theorem low_potential_factor (b u : ℝ) : -2*potential b u=u^2*qLow b u := by
  unfold potential qLow
  ring

theorem high_potential_factor (b u : ℝ) :
    2*(potential b 1-potential b u)=(1-u)^2*qHigh b (1-u) := by
  unfold potential qHigh
  ring

theorem qLow_bounds {b u : ℝ} (hb₀ : 0≤b) (hb₁ : b≤1) (hu₀ : 0≤u) (hu : u≤b) :
    b*(2-b)/6≤qLow b u ∧ qLow b u≤b := by
  have h₁ := mul_nonneg (show 0≤b-u by linarith)
    (show 0≤(2/3)*(1+b)-(u+b)/2 by linarith)
  have h₂ := mul_nonneg hu₀ (show 0≤(2/3)*(1+b)-u/2 by linarith)
  dsimp [qLow]
  constructor <;> nlinarith

theorem qHigh_bounds {b z : ℝ} (hb₀ : 0≤b) (hb₁ : b≤1) (hz₀ : 0≤z) (hz : z≤1-b) :
    (1-b^2)/6≤qHigh b z ∧ qHigh b z≤1-b := by
  have h := qLow_bounds (show 0≤1-b by linarith) (show 1-b≤1 by linarith) hz₀ hz
  have heq : qHigh b z=qLow (1-b) z := by unfold qLow qHigh; ring
  rw [heq]
  constructor
  · nlinarith [h.1]
  · exact h.2

theorem low_slope_bounds {b u : ℝ} (hb₀ : 0≤b) (hb₁ : b≤1)
    (hu₀ : 0≤u) (hu : u≤b) :
    Real.sqrt (b*(2-b)/6)*u≤Real.sqrt (-2*potential b u) ∧
      Real.sqrt (-2*potential b u)≤Real.sqrt b*u := by
  have hq := qLow_bounds hb₀ hb₁ hu₀ hu
  have hfactor : Real.sqrt (-2*potential b u)=u*Real.sqrt (qLow b u) := by
    rw [low_potential_factor, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu₀]
  rw [hfactor]
  constructor
  · have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq.1) hu₀
    nlinarith
  · have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq.2) hu₀
    nlinarith

theorem high_slope_bounds {b u R : ℝ} (hb₀ : 0≤b) (hb₁ : b≤1)
    (hu₀ : b≤u) (hu₁ : u≤1) (hR : 0<R) :
    Real.sqrt ((1-b^2)/6)*(1-u)/R≤Real.sqrt (2*(potential b 1-potential b u))/R ∧
      Real.sqrt (2*(potential b 1-potential b u))/R≤Real.sqrt (1-b)*(1-u)/R := by
  have hq := qHigh_bounds hb₀ hb₁ (show 0≤1-u by linarith) (show 1-u≤1-b by linarith)
  have hfactor : Real.sqrt (2*(potential b 1-potential b u))=(1-u)*Real.sqrt (qHigh b (1-u)) := by
    rw [high_potential_factor, Real.sqrt_mul (sq_nonneg (1-u)), Real.sqrt_sq (by linarith)]
  rw [hfactor]
  constructor
  · apply div_le_div_of_nonneg_right ?_ hR.le
    nlinarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq.1) (show 0≤1-u by linarith)]
  · apply div_le_div_of_nonneg_right ?_ hR.le
    nlinarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq.2) (show 0≤1-u by linarith)]

theorem ratio_squared {b : ℝ} (hb₀ : 0<b) (hb₁ : b<1/2) :
    scaleRatio b^2=1+(1-2*b)/(b^3*(2-b)) := by
  unfold scaleRatio
  have hden : 0<b^3*(2-b) := mul_pos (pow_pos hb₀ 3) (by linarith)
  have hquot := div_nonneg (show 0≤1-2*b by linarith) hden.le
  exact Real.sq_sqrt (by linarith)

theorem ratio_above_two_iff {b : ℝ} (hb₀ : 0<b) (hb₁ : b<1/2) :
    2<scaleRatio b ↔ 0<thresholdQ b := by
  have hden : 0<b^3*(2-b) := mul_pos (pow_pos hb₀ 3) (by linarith)
  have hs := ratio_squared hb₀ hb₁
  have hR : 0≤scaleRatio b := Real.sqrt_nonneg _
  have hid : (scaleRatio b^2-4)*(b^3*(2-b))=thresholdQ b := by
    rw [hs]
    unfold thresholdQ
    have hdiv := div_mul_cancel₀ (1-2*b) (ne_of_gt hden)
    linear_combination hdiv
  constructor
  · intro h
    have hp := mul_pos (show 0<scaleRatio b^2-4 by nlinarith) hden
    linarith
  · intro h
    have hdiff : 0<scaleRatio b^2-4 := by
      by_contra hn
      have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hden.le
      linarith
    nlinarith

theorem ratio_from_critical_root {b astar : ℝ} (hb₀ : 0<b) (hb₁ : b<1/2)
    (hastar : astar ∈ Set.Icc 0 (1/2)) (hroot : thresholdQ astar=0) (hb : b<astar) :
    2<scaleRatio b := by
  apply (ratio_above_two_iff hb₀ hb₁).mpr
  have h := thresholdQ_strictAnti ⟨hb₀.le, hb₁.le⟩ hastar hb
  linarith

theorem two_scale_low {b u lambda : ℝ} (hb₀ : 0≤u) (hub : u≤b) (hu₁ : u≤1)
    (hl : 1≤lambda) : 0≤lambda^2*(-f b u)+f b u := by
  have hf : f b u≤0 := mul_nonpos_of_nonneg_of_nonpos
    (weight_nonneg hb₀ hu₁) (sub_nonpos.mpr hub)
  have hp := mul_nonneg (show 0≤lambda^2-1 by nlinarith) (neg_nonneg.mpr hf)
  nlinarith

theorem two_scale_high {b u lambda R : ℝ} (hu₀ : 0≤u) (hu₁ : u≤1) (hbu : b≤u)
    (hR : 0<R) (hl₀ : 0≤lambda) (hl : lambda≤R) :
    0≤lambda^2*(-f b u/R^2)+f b u := by
  have hf : 0≤f b u := mul_nonneg (weight_nonneg hu₀ hu₁) (sub_nonneg.mpr hbu)
  have hp := mul_nonneg (show 0≤R^2-lambda^2 by nlinarith) hf
  have hsq : 0<R^2 := sq_pos_of_pos hR
  have hdiv := div_mul_cancel₀ (-f b u) (ne_of_gt hsq)
  nlinarith

theorem junction_second_order_admissible {r R : ℝ} (hr : 2<r) (hR : r<R) :
    1<(r^2+2)/2 ∧ (r^2+2)/2<R^2 := by
  constructor <;> nlinarith [sq_nonneg (R-r)]

theorem positive_jump {b p R : ℝ} (hb₀ : 0<b) (hb₁ : b<1) (hp : 0<p) (hR : 1<R) :
    0<f' b b*p*(1-R⁻¹^2) := by
  have hf : f' b b=b*(1-b) := by unfold f'; ring
  have hinv : 0<R⁻¹ := inv_pos.mpr (by linarith)
  have hinvone : R⁻¹<1 := (inv_lt_one₀ (by linarith)).mpr hR
  rw [hf]
  exact mul_pos (mul_pos (mul_pos hb₀ (by linarith)) hp) (by nlinarith)

end
end Pinning.Lattice
