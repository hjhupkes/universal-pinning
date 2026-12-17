module

public import Pinning.Section11Basic

/-! Quantitative exponential slack used in Theorem 11 (abstract main
theorem). The bound is explicit and holds for every positive step. -/
@[expose] public section
noncomputable section
namespace Pinning.Series.Section11
open Real Filter Asymptotics
open scoped Topology

/-- Polynomial factors can be absorbed only after giving up positive rate. -/
theorem polynomial_exponential_absorption (N : ℕ) {c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) :
    δ⁻¹ ^ N * exp (-c / δ) ≤ (N.factorial : ℝ) / c ^ N := by
  have hx : 0 ≤ c / δ := le_of_lt (div_pos hc hδ)
  have h := Real.pow_div_factorial_le_exp (c / δ) hx N
  have hf : (0 : ℝ) < N.factorial := by positivity
  have hcN : 0 < c ^ N := pow_pos hc N
  have he : 0 < exp (c / δ) := exp_pos _
  have heq : exp (-c / δ) = (exp (c / δ))⁻¹ := by
    rw [← exp_neg]
    congr 1
    ring
  rw [div_le_iff₀ hf] at h
  rw [heq]
  have hh : (c / δ) ^ N / exp (c / δ) ≤ (N.factorial : ℝ) :=
    (div_le_iff₀ he).2 (by simpa [mul_comm] using h)
  apply (le_div_iff₀ hcN).2
  convert hh using 1; field_simp; ring

theorem exponential_rate_slack (N : ℕ) (a : ℝ) {c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) :
    δ⁻¹ ^ N * exp (-(a + 2 * c) / δ) ≤
      ((N.factorial : ℝ) / c ^ N) * exp (-(a + c) / δ) := by
  have he : exp (-(a + 2 * c) / δ) =
      exp (-c / δ) * exp (-(a + c) / δ) := by
    rw [← exp_add]
    congr 1
    ring
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (polynomial_exponential_absorption N hc hδ)
    (exp_pos _).le

theorem polynomial_exponential_limit (N : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun δ : ℝ => δ⁻¹ ^ N * exp (-c / δ)) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 0) := by
  have ht : Tendsto (fun δ : ℝ => c / δ) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (tendsto_inv_nhdsGT_zero).const_mul_atTop hc
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp ht
  have h' := h.const_mul (c⁻¹ ^ N)
  convert h' using 1
  · ext δ
    simp only [Function.comp_apply]
    rw [show -c / δ = -(c / δ) by ring]
    simp only [div_eq_mul_inv, mul_pow, ← mul_assoc]
    simp only [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hc.ne'), one_mul]
  · simp

/-- Error assembly once the exact identity and its estimates have been proved.
This is a fully proved inequality, not a certificate of those antecedents. -/
theorem abstract_error_assembly {S M cut fast : ℂ} {Ccut Cfast a c δ : ℝ}
    (h : S = M + cut + fast)
    (hcut : ‖cut‖ ≤ Ccut * exp (-a / δ))
    (hfast : ‖fast‖ ≤ Cfast * exp (-(a + c) / δ)) :
    ‖S - M‖ ≤ Ccut * exp (-a / δ) + Cfast * exp (-(a + c) / δ) := by
  have hs : S - M = cut + fast := by rw [h]; ring
  rw [hs]
  exact (norm_add_le cut fast).trans (add_le_add hcut hfast)

end Pinning.Series.Section11
