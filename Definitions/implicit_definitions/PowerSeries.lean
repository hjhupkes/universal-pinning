import Pinning.PinningAudit
import Pinning.BalancedEntireSeparatrices

set_option autoImplicit false
namespace Pinning.DefinitionChecks

open Filter Pinning.Lattice Pinning.Series

/- Section 4.1. Lean stores the coefficients before the alternating signs
    are inserted. The multiplier in its recurrence is the reciprocal of βₖ. -/

theorem power_series (h : ℝ) (t : ℂ) :
    canonicalQ h t =
      ∑' k : ℕ, (-1 : ℂ)^(k-1) * (coefficients (characteristicExponent h) k : ℂ) * t^k :=
  rfl

theorem convolution_coefficients (a : ℕ → ℝ) (k : ℕ) :
    pair a k = (∑ j ∈ Finset.range (k-1), a (j+1) * a (k-1-j)) ∧
    triple a k = (∑ j ∈ Finset.range (k-1), a (j+1) * pair a (k-1-j)) :=
  ⟨rfl, rfl⟩

theorem coefficient_recurrence {δ : ℝ} (hδ : 0 < δ) :
    let a := coefficients δ
    a 0 = 0 ∧ a 1 = 1 ∧ ∀ k : ℕ, 2 ≤ k →
      a k = (2 * (Real.cosh δ - 1) / (Real.cosh (δ*k) - Real.cosh δ)) *
        (triple a k + 3/2 * pair a k) := by
  intro a
  have ha : IsCoefficientSequence δ a := coefficients_satisfy_recurrence hδ
  refine ⟨ha.zero, ha.one, ?_⟩
  intro k hk
  rw [← ha.recurrence k hk]
  have hβ : 2 * (Real.cosh δ - 1) / (Real.cosh (δ*k) - Real.cosh δ) =
      (multiplier δ k)⁻¹ := by rw [multiplier, inv_div]
  rw [hβ, inv_mul_cancel_left₀ (multiplier_pos δ hδ hk).ne']

#check_certificate Pinning.DefinitionChecks.power_series
#check_certificate Pinning.DefinitionChecks.convolution_coefficients
#check_certificate Pinning.DefinitionChecks.coefficient_recurrence

end Pinning.DefinitionChecks
