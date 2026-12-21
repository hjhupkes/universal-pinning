import Pinning.PinningAudit
import Pinning.ConstrainedMinimum

set_option autoImplicit false
namespace Pinning.DefinitionChecks

open Filter Pinning.Lattice

/-- Definition 3.2 sorts the entries at sites -N through N with repetitions.
    The two fixed endpoints are supplied by the extension outside the list. -/
theorem sorted_competitor (v : ℤ → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (N : ℕ) :
    let xs := (List.range (2*N+1)).map (fun i => v (-(N:ℤ) + i))
    ∃ (ys : List ℝ) (j : ℤ), ys.Perm xs ∧ ys.Pairwise (· ≤ ·) ∧
      let vHat := fun i => finiteBalancedProfile ys (i+j)
      OrderedBalancedCrossing vHat ∧ (∀ i, 1/2 ≤ vHat i ↔ 1 ≤ i) ∧
      Tendsto vHat atBot (nhds 0) ∧ Tendsto vHat atTop (nhds 1) := by
  intro xs
  have hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1 := by
    intro x h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact hv _
  obtain ⟨ys, j, hp, ho, _, _, h⟩ := sorted_competitor_placement xs hx
  exact ⟨ys, j, hp, ho, h⟩

/-- Zero extension on the left and one extension after the final entry. -/
theorem sorted_extension (ys : List ℝ) (i : ℤ) :
    finiteBalancedProfile ys i = if i < 0 then 0 else ys.getD i.toNat 1 :=
  rfl

#check_certificate Pinning.DefinitionChecks.sorted_competitor
#check_certificate Pinning.DefinitionChecks.sorted_extension

end Pinning.DefinitionChecks
