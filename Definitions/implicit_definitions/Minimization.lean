import Pinning.PinningAudit
import Pinning.ConstrainedMinimum

set_option autoImplicit false
namespace Pinning.DefinitionChecks

open Filter Pinning.Lattice

/- Section 3. The compact crossing class and its finite-energy members. -/

theorem crossing_class (u : ℤ → ℝ) :
    OrderedBalancedCrossing u ↔
      (∀ i, 0 ≤ u i ∧ u i ≤ u (i+1) ∧ u (i+1) ≤ 1) ∧ u 0 ≤ 1/2 ∧ 1/2 ≤ u 1 := by
  constructor
  · rintro ⟨hb, hm, hc⟩
    exact ⟨fun i => ⟨(hb i).1, hm (by omega), (hb (i+1)).2⟩, hc⟩
  · rintro ⟨hb, hc⟩
    exact ⟨fun i => ⟨(hb i).1, (hb i).2.1.trans (hb i).2.2⟩,
      monotone_int_of_le_succ (fun i => (hb i).2.1), hc⟩

/-- Adding finite energy to the closed crossing conditions gives M_d,
    including both limits required by the admissible class. -/
theorem admissible_crossing {d : ℝ} (hd : 0 < d) (u : ℤ → ℝ) :
    (OrderedBalancedCrossing u ∧ Summable (balancedActionTerm d u)) ↔
      Tendsto u atBot (nhds 0) ∧ Tendsto u atTop (nhds 1) ∧
      Summable (balancedActionTerm d u) ∧
      (∀ i, 0 ≤ u i ∧ u i ≤ u (i+1) ∧ u (i+1) ≤ 1) ∧ u 0 ≤ 1/2 ∧ 1/2 ≤ u 1 := by
  rw [← crossing_class]
  constructor
  · rintro ⟨hc, hs⟩
    obtain ⟨hl, hr⟩ := finite_ordered_balanced_action_end_states hd.le hc hs
    exact ⟨hl, hr, hs, hc⟩
  · exact fun h => ⟨h.2.2.2, h.2.2.1⟩

theorem heaviside_step (d : ℝ) :
    (∀ i, balancedStep i = if i ≤ 0 then 0 else 1) ∧
      OrderedBalancedCrossing balancedStep ∧
      balancedAction d balancedStep = ENNReal.ofReal (d/2) :=
  ⟨fun _ => rfl, balanced_step_crossing, balanced_step_energy d⟩

/-- Use the infimum over M_d itself as the lower bound in Lemma 3.1. -/
theorem minimizing_sequence {d : ℝ} (hd : 0 < d) (v : ℕ → ℤ → ℝ) :
    let M := {u | OrderedBalancedCrossing u ∧ Summable (balancedActionTerm d u)}
    let m := sInf (balancedAction d '' M)
    (∀ n, v n ∈ M) → Tendsto (fun n => balancedAction d (v n)) atTop (nhds m) →
      ∃ u, OrderedBalancedCrossing u ∧ balancedAction d u = m ∧
        Tendsto u atBot (nhds 0) ∧ Tendsto u atTop (nhds 1) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (v ∘ φ) atTop (nhds u) := by
  intro M m hv hlim
  have lower (u) (hc : OrderedBalancedCrossing u) (hs : Summable (balancedActionTerm d u)) :
      m ≤ balancedAction d u := sInf_le ⟨u, ⟨hc, hs⟩, rfl⟩
  have hm := ne_top_of_le_ne_top (hv 0).2.tsum_ofReal_ne_top
    (lower (v 0) (hv 0).1 (hv 0).2)
  exact normalized_minimizing_subsequence hd.le hm lower (fun n => (hv n).1) hlim

theorem truncation (s : ℝ) : balancedClamp s = max 0 (min s 1) := rfl

theorem finite_path_energy (d : ℝ) (xs : List ℝ) :
    finiteBalancedAction d 0 1 xs =
      d/2 * pathSquaredJumps 0 xs 1 + (xs.map balancedWell).sum := rfl

#check_certificate Pinning.DefinitionChecks.crossing_class
#check_certificate Pinning.DefinitionChecks.admissible_crossing
#check_certificate Pinning.DefinitionChecks.heaviside_step
#check_certificate Pinning.DefinitionChecks.minimizing_sequence
#check_certificate Pinning.DefinitionChecks.truncation
#check_certificate Pinning.DefinitionChecks.finite_path_energy

end Pinning.DefinitionChecks
