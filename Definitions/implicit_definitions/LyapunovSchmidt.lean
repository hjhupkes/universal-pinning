import Pinning.PinningAudit
import Pinning.LyapunovSchmidtReduction

set_option autoImplicit false
namespace Pinning.DefinitionChecks

open Filter Pinning.Lattice

/- Section 5. The kernel K, its orthogonal complement and the reduced energy.
   In this section Q is the orthogonal projection onto Kᗮ. -/

theorem kernel_projection {d : ℝ} (hd : 0 < d) {u : ℤ → ℝ}
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (φ x : LatticeL2) (hφ : ‖φ‖ = 1)
    (hk : φ ∈ (balancedHessianOperator d u hu).ker) :
    let K := (balancedHessianOperator d u hu).ker
    Kᗮ.orthogonalProjectionOnto x = 0 ↔ x - (inner ℝ φ x) • φ = 0 := by
  intro K
  constructor
  · exact hessian_projection_zero_unit hd hu hφ hk
  · intro h
    apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
    rw [Submodule.orthogonal_orthogonal]
    exact (sub_eq_zero.mp h).symm ▸ K.smul_mem (inner ℝ φ x) hk

/-- The correction y belongs to the orthogonal complement of the unit kernel
    vector. The second coordinate used in Lean is b, with balance at b = 1/2. -/
theorem range_equation {d : ℝ} (hd : 0 < d) {u : ℤ → ℝ}
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hs : Summable (balancedActionTerm d u))
    (hstat : ∀ i, lineResidual (1/2) d u i = 0)
    (hn : (balancedHessianOperator d u hu).ker ≠ ⊥) :
    ∃ (φ : LatticeL2) (y : ℝ × ℝ → LatticeL2), ‖φ‖ = 1 ∧
      φ ∈ (balancedHessianOperator d u hu).ker ∧ AnalyticAt ℝ y (0,1/2) ∧
      y (0,1/2) = 0 ∧ (∀ p, inner ℝ φ (y p) = 0) ∧
      ∀ᶠ p in nhds ((0:ℝ),(1/2:ℝ)),
        (balancedHessianOperator d u hu).kerᗮ.orthogonalProjectionOnto
          (relativeActionGradient hd u hu hs (reducedProfile φ y p) p.2) = 0 := by
  obtain ⟨φ, y, hφ, hk, ha, hz, ho, hp⟩ :=
    balanced_scalar_analytic_reduction hd hu hs hstat hn
  refine ⟨φ, y, hφ, hk, ha, hz, ho, ?_⟩
  filter_upwards [hp] with p h
  exact (kernel_projection hd hu φ _ hφ hk).mpr h

theorem reduced_profile_and_energy (d : ℝ) (u : ℤ → ℝ) (φ : LatticeL2)
    (y : ℝ × ℝ → LatticeL2) (s α : ℝ) :
    let p : ℝ × ℝ := (s, 1/2 + α)
    reducedProfile φ y p = s • φ + y p ∧
      scalarRelativeAction d u φ y p = relativeAction d (1/2 + α) u (s • φ + y p) :=
  ⟨rfl, rfl⟩

/-- On the range equation, G is both the remaining scalar component and ∂ₛe. -/
theorem reduced_scalar (d b : ℝ) (B : RelativeActionBackground)
    {φ : LatticeL2} (hφ : ‖φ‖ = 1) (y : ℝ × ℝ → LatticeL2) (s : ℝ)
    (hy : DifferentiableAt ℝ (fun t => y (t,b)) s)
    (ho : ∀ᶠ t in nhds s, inner ℝ φ (y (t,b)) = 0)
    (hp : let A := relativeGradient d B (reducedProfile φ y (s,b)) b
          A - (inner ℝ φ A) • φ = 0) :
    deriv (fun t => scalarRelativeAction d B.profile φ y (t,b)) s =
      inner ℝ φ (relativeGradient d B (reducedProfile φ y (s,b)) b) :=
  (reduced_relative_action_derivative d b B hφ hy.hasDerivAt ho hp).deriv

#check_certificate Pinning.DefinitionChecks.kernel_projection
#check_certificate Pinning.DefinitionChecks.range_equation
#check_certificate Pinning.DefinitionChecks.reduced_profile_and_energy
#check_certificate Pinning.DefinitionChecks.reduced_scalar

end Pinning.DefinitionChecks
