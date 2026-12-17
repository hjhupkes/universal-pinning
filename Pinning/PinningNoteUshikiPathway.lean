import PinningNoteSpatial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false
noncomputable section
open Complex Filter
open scoped Topology
namespace PinningNote

/-- The balanced multiplier removes the need to classify all univalent
entire functions: differentiability at the origin suffices. -/
theorem contraction_homogeneity_linear {g : ℂ → ℂ} {ρ c : ℂ}
    (hρ : ρ ≠ 0) (hρnorm : ‖ρ‖ < 1)
    (hg : HasDerivAt g c 0) (hg0 : g 0 = 0)
    (hscale : ∀ z, g (ρ*z) = ρ*g z) :
    ∀ z, g z = c*z := by
  have hiter : ∀ (n : ℕ) (z : ℂ), g (ρ^n*z) = ρ^n*g z := by
    intro n z
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, hscale, ih]
      ring
  intro z
  by_cases hz : z = 0
  · simp [hz, hg0]
  have ht : Tendsto (fun n : ℕ => ρ^n*z) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hρnorm).mul_const z
  have htn : Tendsto (fun n : ℕ => ρ^n*z) atTop (nhdsWithin 0 {0}ᶜ) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨ht, Filter.Eventually.of_forall (fun n => by
      simpa using mul_ne_zero (pow_ne_zero n hρ) hz)⟩
  have hs := hg.tendsto_slope.comp htn
  change Tendsto (fun n : ℕ => slope g 0 (ρ^n*z)) atTop (nhds c) at hs
  have he : (fun n : ℕ => slope g 0 (ρ^n*z)) = fun _ => g z/z := by
    funext n
    simp only [slope, sub_zero, hg0, smul_eq_mul, hiter, vsub_eq_sub]
    field_simp
  rw [he] at hs
  have hc : g z/z = c := tendsto_nhds_unique tendsto_const_nhds hs
  exact (div_eq_iff hz).mp hc

/-- Once the parameter change is reciprocal-linear, distinct endpoint
values contradict Liouville. No separatrix theorem is an input. -/
theorem reciprocal_entire_curves_impossible
    {S T : ℂ → ℂ × ℂ} {c : ℂ} (_hc : c ≠ 0)
    (hS : Differentiable ℂ S) (hT : ContinuousAt T 0)
    (hend : S 0 ≠ T 0)
    (hmatch : ∀ z : ℂ, z ≠ 0 → S z = T ((c*z)⁻¹)) : False := by
  have hi : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (nhds 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded
  have harg : Tendsto (fun z : ℂ => (c*z)⁻¹) (cocompact ℂ) (nhds 0) := by
    simpa only [mul_inv_rev, zero_mul] using hi.mul_const c⁻¹
  have ht : Tendsto S (cocompact ℂ) (nhds (T 0)) := by
    apply (hT.tendsto.comp harg).congr'
    filter_upwards [isCompact_singleton.compl_mem_cocompact] with z hz
    exact (hmatch z (by simpa using hz)).symm
  exact hend (hS.apply_eq_of_tendsto_cocompact 0 ht)

/-- Exact terminal contract for the proposed reciprocal-extension route.
Construction of g from a common analytic arc, including its regularity
at zero, is deliberately a hypothesis rather than an imported theorem. -/
theorem analytic_reciprocal_overlap_impossible
    {S T : ℂ → ℂ × ℂ} {g : ℂ → ℂ} {ρ : ℂ}
    (hρ : ρ ≠ 0) (hρnorm : ‖ρ‖ < 1)
    (hS : Differentiable ℂ S) (hT : ContinuousAt T 0)
    (hend : S 0 ≠ T 0) (hg : DifferentiableAt ℂ g 0)
    (hg0 : g 0 = 0) (hne : ∃ z, g z ≠ 0)
    (hscale : ∀ z, g (ρ*z) = ρ*g z)
    (hmatch : ∀ z, g z ≠ 0 → S z = T ((g z)⁻¹)) : False := by
  have hlin := contraction_homogeneity_linear hρ hρnorm hg.hasDerivAt hg0 hscale
  have hc : deriv g 0 ≠ 0 := by
    intro hc
    obtain ⟨z, hz⟩ := hne
    exact hz (by rw [hlin z, hc, zero_mul])
  apply reciprocal_entire_curves_impossible hc hS hT hend
  intro z hz
  rw [← hlin z]
  exact hmatch z (by rw [hlin z]; exact mul_ne_zero hc hz)

end PinningNote
