module

public import ContRegimeI.Construction
public import ContRegimeI.Gap
public import ContRegimeI.RealBounds
public import ContRegimeI.RevisedDecay

/-! Entry point for the Section 3 certificate.

`section3_decay_certificate` instantiates all five decay lemmas with the actual,
uniquely constructed sequence. No inequality or numerical estimate is assumed.
The fields include the revised F₂ envelope and its enlarged range. See CERTIFICATE.txt for the
precise coverage of the additional front and gap claims and numerical observations.
-/
@[expose] public section
namespace ContRegimeI
open Filter
open scoped Topology

/-- The five decay lemmas and the coefficient root limit, in one statement. -/
structure DecayCertificate (δ : ℝ) (N : ℕ → ℝ) : Prop where
  normalized : IsSequence δ N
  positive : ∀ k, 1 ≤ k → 0 < N k
  apriori : ∀ k, N k ≤ 1
  superexponential : ∀ ρ : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ k : ℕ, N k ≤ C * Real.exp (-ρ * δ * k)
  global_multiplier_bound : ∀ k : ℕ, 2 ≤ k →
    Real.exp (δ * k) ≤ sharpMultiplierConstant δ * multiplier δ k
  global_majorant_bound : δ ≤ 1 / 2 → ∀ k : ℕ,
    N k ≤ (29 / 10) * (1 + δ * k)^2 * Real.exp (-(δ * k))
  multiplier_lower_bound : ∀ k : ℕ, Real.log (2 * Real.cosh δ) < δ * k →
    (Real.exp (δ * k) / 2 - Real.cosh δ) / (δ^2 * Real.cosh δ) ≤ multiplier δ k ∧
    0 < (Real.exp (δ * k) / 2 - Real.cosh δ) / (δ^2 * Real.cosh δ)
  first_bootstrap_bound : ∀ k : ℕ, Real.log (2 * Real.cosh δ) < δ * k →
    N k ≤ firstEnvelope δ (δ * k)
  first_bootstrap_rounded : δ ≤ 1 / 2 → ∀ k : ℕ, 2 ≤ δ * k →
    N k ≤ (29 / 10) * (δ * k)^2 * Real.exp (-(δ * k))
  second_bootstrap_bound : δ ≤ 1 / 2 → ∀ k : ℕ,
    Real.log (2 * Real.cosh δ) < δ * k →
    N k ≤ revisedSecondEnvelope δ (δ * k)
  second_bootstrap_sharp : δ ≤ 1 / 2 → ∀ k : ℕ, 15 ≤ δ * k →
    N k ≤ (76 / 1000) * (δ * k)^8 * Real.exp (-2 * (δ * k))
  second_bootstrap_rounded : δ ≤ 1 / 2 → ∀ k : ℕ, 15 ≤ δ * k →
    N k ≤ (23 / 100) * (δ * k)^8 * Real.exp (-2 * (δ * k))
  root_limit : Tendsto (fun k : ℕ => (N k)^((k : ℝ)⁻¹)) atTop (𝓝 0)

/-- Kernel-checked certificate for all five decay lemmas, for every δ > 0. -/
theorem section3_decay_certificate (δ : ℝ) (hδ : 0 < δ) :
    DecayCertificate δ (coefficients δ) where
  normalized := coefficients_isSequence hδ
  positive := fun _ hk => sequence_pos hδ (coefficients_isSequence hδ) hk
  apriori := fun k => (sequence_bounds hδ (coefficients_isSequence hδ) k).2
  superexponential := superexponential_decay hδ (coefficients_isSequence hδ)
  global_multiplier_bound := multiplier_exp_bound_sharp hδ
  global_majorant_bound := fun hδ' => global_majorant hδ hδ' (coefficients_isSequence hδ)
  multiplier_lower_bound := multiplier_exp_lower δ hδ
  first_bootstrap_bound := first_bootstrap hδ (coefficients_isSequence hδ)
  first_bootstrap_rounded := fun hδ' =>
    first_bootstrap_simplified hδ hδ' (coefficients_isSequence hδ)
  second_bootstrap_bound := fun hδ' =>
    revised_second_bootstrap hδ hδ' (coefficients_isSequence hδ)
  second_bootstrap_sharp := fun hδ' =>
    revised_second_bootstrap_sharp hδ hδ' (coefficients_isSequence hδ)
  second_bootstrap_rounded := fun hδ' =>
    revised_second_bootstrap_rounded hδ hδ' (coefficients_isSequence hδ)
  root_limit := coefficient_root_tendsto_zero hδ (coefficients_isSequence hδ)

theorem section3_entire_front (δ : ℝ) (hδ : 0 < δ) (lam : ℝ) :
    Differentiable ℂ (generating (coefficients δ)) ∧
    Differentiable ℂ (front (coefficients δ) lam) :=
  ⟨generating_entire hδ (coefficients_isSequence hδ),
    front_entire hδ (coefficients_isSequence hδ) lam⟩

end ContRegimeI
