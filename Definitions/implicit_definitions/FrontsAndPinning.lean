import Pinning.PinningAudit
import Pinning.IncreasingFrontPersistence

set_option autoImplicit false
namespace Pinning.DefinitionChecks

open Filter Pinning.Lattice

/- Section 1. The parameter half-strip, the stationary problem and the pinning set. -/

theorem cubic_reaction (a s : ℝ) : f a s = s * (1-s) * (s-a) := rfl

theorem stationary_equation (a d : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    lineResidual a d u i =
      d * (u (i+1) - 2*u i + u (i-1)) + u i * (1-u i) * (u i-a) := by
  unfold lineResidual stationaryResidual f
  ring

/-- Membership includes the non-strict range and order, with limits (1.2). -/
theorem pinning_set (a d : ℝ) :
    (0 < d ∧ a ∈ pinningSet d) ↔
      (a,d) ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Ioi (0:ℝ) ∧
      ∃ u : ℤ → ℝ, (∀ i, u i ∈ Set.Icc (0:ℝ) 1) ∧ Monotone u ∧
        (∀ i, lineResidual a d u i = 0) ∧
        Tendsto u atBot (nhds 0) ∧ Tendsto u atTop (nhds 1) := by
  simp only [pinningSet, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, Set.mem_Ioi]
  tauto

theorem increasing_front (a d : ℝ) (u : ℤ → ℝ) :
    IncreasingFront a d u ↔
      (∀ i, 0 < u i ∧ u i < 1) ∧ StrictMono u ∧
      (∀ i, lineResidual a d u i = 0) ∧
      Tendsto u atBot (nhds 0) ∧ Tendsto u atTop (nhds 1) := Iff.rfl

/-- Whenever the endpoints are attained, the order bounds used in Lean
    coincide with the paper's minimum and maximum. -/
theorem pinning_edges {d l r : ℝ}
    (hl : IsLeast (pinningSet d) l) (hr : IsGreatest (pinningSet d) r) :
    sInf (pinningSet d) = l ∧ sSup (pinningSet d) = r :=
  ⟨hl.csInf_eq, hr.csSup_eq⟩

#check_certificate Pinning.DefinitionChecks.cubic_reaction
#check_certificate Pinning.DefinitionChecks.stationary_equation
#check_certificate Pinning.DefinitionChecks.pinning_set
#check_certificate Pinning.DefinitionChecks.increasing_front
#check_certificate Pinning.DefinitionChecks.pinning_edges

end Pinning.DefinitionChecks
