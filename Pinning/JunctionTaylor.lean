import Pinning.ProfileTaylor
import Pinning.Blocking

set_option autoImplicit false
open scoped ContDiff
namespace Pinning.Lattice
noncomputable section

def sampleKappa (b : ℝ) := 2*Real.sqrt (-2*potential b b)-
  Real.sqrt (2*(potential b 1-potential b b))

theorem sample_profile_initial {b : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z) : Z 0=b := by
  rcases hZ with rfl | rfl
  · exact (continuumLow_properties hb₀ hb₁).1
  · exact (continuumHigh_properties hb₀ hb₁).1

theorem sample_slope_le_one {b x : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z) (hx : 0 ≤ x) :
    |deriv Z x| ≤ 1 := by
  have hr := (sample_profile_calculus hb₀ hb₁ hZ x hx).1
  rcases hZ with rfl | rfl
  · have hs : Real.sqrt b ≤ 1 := by simpa using Real.sqrt_le_sqrt hb₁.le
    exact (continuum_profile_slope_bounds hb₀ hb₁ hx).1.trans
      (by nlinarith [mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.mpr hr.2.le)])
  · have hs : Real.sqrt (1-b) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (show 1-b ≤ 1 by linarith)
    exact (continuum_profile_slope_bounds hb₀ hb₁ hx).2.trans
      (by nlinarith [mul_nonneg (Real.sqrt_nonneg (1-b)) hr.1.le])

theorem sample_third_derivative_bound {b x : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z) (hx : 0 ≤ x) :
    |iteratedDeriv 3 Z x| ≤ 1 := by
  rw [sample_third_derivative hb₀ hb₁ hZ hx,abs_mul,abs_neg]
  have hr := (sample_profile_calculus hb₀ hb₁ hZ x hx).1
  have hf := (derivative_bounds hb₀.le hb₁.le hr.1.le hr.2.le).1
  exact (mul_le_mul_of_nonneg_right hf (abs_nonneg _)).trans
    (by simpa using sample_slope_le_one hb₀ hb₁ hZ hx)

theorem sample_taylor_quadratic_zero {b s : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z) (hs : 0 < s) :
    taylorWithinEval Z 2 (Set.uIcc 0 s) 0 s=b+s*deriv Z 0 := by
  have hd (n : ℕ) : iteratedDerivWithin n Z (Set.uIcc 0 s) 0=iteratedDeriv n Z 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hs.ne)
      ((sample_profile_smooth_at hb₀ hb₁ hZ le_rfl).of_le (by simp)) (by simp)
  rw [taylorWithinEval_succ Z 1 (Set.uIcc 0 s) 0 s,
    taylorWithinEval_succ Z 0 (Set.uIcc 0 s) 0 s,taylor_within_zero_eval]
  norm_num [hd,iteratedDeriv_one,sample_second_derivative hb₀ hb₁ hZ le_rfl,
    sample_profile_initial hb₀ hb₁ hZ,smul_eq_mul,f]

theorem sample_junction_taylor_remainder {b s : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z) (hs : 0 < s) :
    |Z s-(b+s*deriv Z 0)| ≤ s^3/6 := by
  have hf : ContDiffOn ℝ (2+1:ℕ) Z (Set.uIcc 0 s) := by
    intro x hx
    have hx₀ : 0 ≤ x := (le_min le_rfl hs.le).trans hx.1
    exact (sample_profile_smooth_at hb₀ hb₁ hZ hx₀).contDiffWithinAt.of_le (by simp)
  obtain ⟨z,hz,heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2) hs.ne hf
  rw [sample_taylor_quadratic_zero hb₀ hb₁ hZ hs] at heq
  have hz₀ : 0 ≤ z := by simpa [min_eq_left hs.le] using hz.1.le
  have hbnd := sample_third_derivative_bound hb₀ hb₁ hZ hz₀
  rw [heq]
  norm_num [abs_div,abs_mul,abs_pow,abs_of_pos hs]
  nlinarith [mul_le_mul_of_nonneg_right hbnd (pow_nonneg hs.le 3)]

theorem sampled_junction_difference {b s : ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hs : 0 < s) :
    continuumHigh b s+2*continuumLow b s-3*b ≤ -sampleKappa b*s+s^3/2 := by
  have hX := (abs_le.mp (sample_junction_taylor_remainder hb₀ hb₁
    (show IsSampleProfile b (continuumHigh b) from Or.inr rfl) hs)).2
  have hY := (abs_le.mp (sample_junction_taylor_remainder hb₀ hb₁
    (show IsSampleProfile b (continuumLow b) from Or.inl rfl) hs)).2
  have hdx := continuumHigh_slope hb₀ hb₁ (x:=0) le_rfl
  have hdy := continuumLow_slope hb₀ hb₁ (x:=0) le_rfl
  rw [(continuumHigh_properties hb₀ hb₁).1] at hdx
  rw [(continuumLow_properties hb₀ hb₁).1] at hdy
  dsimp [sampleKappa]
  rw [hdx] at hX
  rw [hdy] at hY
  nlinarith

theorem sampleKappa_positive {b : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1/2)
    (hQ : thresholdQ b < 0) : 0 < sampleKappa b := by
  have hbb : potential b b ≤ 0 := by
    rw [(potential_values b).2]
    have hp := mul_pos (pow_pos hb₀ 3) (show 0 < 2-b by linarith)
    linarith
  have hh : 0 ≤ potential b 1-potential b b := by rw [(potential_values b).1]; linarith
  apply (strict_flux_balance hbb hh).mpr
  rw [flux_polynomial]
  linarith

end
end Pinning.Lattice
