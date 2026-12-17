import Pinning.BalancedAction
import Mathlib.Order.Int.LeastGreatest

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem balanced_action_integer_translate (d : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    balancedAction d (fun k => u (k+j))=balancedAction d u := by
  have he : ∀ k, balancedActionTerm d (fun k => u (k+j)) k=balancedActionTerm d u (k+j) := by
    intro k
    simp only [balancedActionTerm,show k+1+j=k+j+1 by omega]
  unfold balancedAction
  simp_rw [he]
  exact (Equiv.addRight j).tsum_eq (fun k => ENNReal.ofReal (balancedActionTerm d u k))

theorem balanced_connection_crossing {u : ℤ → ℝ}
    (hl : Filter.Tendsto u Filter.atBot (nhds 1))
    (hr : Filter.Tendsto u Filter.atTop (nhds 0)) :
    ∃ j : ℤ, 1/2 ≤ u j ∧ u (j+1) < 1/2 := by
  obtain ⟨L,hL⟩ := Filter.eventually_atBot.mp
    (hl.eventually (eventually_gt_nhds (by norm_num : (1:ℝ)/2 < 1)))
  obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp
    (hr.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨j,hj,hmax⟩ := Int.exists_greatest_of_bdd
    (P:=fun k => 1/2 ≤ u k)
    ⟨J,by
      intro k hk
      by_contra hn
      have hh := hJ k (by omega)
      linarith⟩ ⟨L,(hL L le_rfl).le⟩
  refine ⟨j,hj,?_⟩
  by_contra hn
  have h := hmax (j+1) (le_of_not_gt hn)
  omega

theorem ordered_balanced_minimum_without_anchor {d : ℝ} {s : ℤ → ℝ}
    (hmin : ∀ v : ℤ → ℝ, OrderedBalancedCrossing v → balancedAction d s ≤ balancedAction d v)
    {u : ℤ → ℝ} (hur : ∀ k, 0 ≤ u k ∧ u k ≤ 1) (hum : Antitone u)
    (hul : Filter.Tendsto u Filter.atBot (nhds 1))
    (hurgt : Filter.Tendsto u Filter.atTop (nhds 0)) :
    balancedAction d s ≤ balancedAction d u := by
  obtain ⟨j,hj,hj1⟩ := balanced_connection_crossing hul hurgt
  have hc : OrderedBalancedCrossing (fun k => u (k+j)) := by
    refine ⟨fun k => hur _,?_,?_,?_⟩
    · intro k l hkl
      exact hum (by omega)
    · simpa using hj
    · simpa [add_comm] using hj1.le
  simpa only [balanced_action_integer_translate] using hmin _ hc

theorem ordered_balanced_real_action_minimum {d : ℝ} {s v : ℤ → ℝ}
    (hd : 0 ≤ d)
    (hmin : ∀ u : ℤ → ℝ, OrderedBalancedCrossing u → balancedAction d s ≤ balancedAction d u)
    (hvr : ∀ k, 0 ≤ v k ∧ v k ≤ 1) (hvm : Antitone v)
    (hvl : Filter.Tendsto v Filter.atBot (nhds 1))
    (hvrgt : Filter.Tendsto v Filter.atTop (nhds 0))
    (hvsum : Summable (balancedActionTerm d v)) :
    (∑' k, balancedActionTerm d s k) ≤ ∑' k, balancedActionTerm d v k := by
  have h := ENNReal.toReal_mono hvsum.tsum_ofReal_ne_top
    (ordered_balanced_minimum_without_anchor hmin hvr hvm hvl hvrgt)
  change (balancedAction d s).toReal ≤ (balancedAction d v).toReal at h
  simpa only [balanced_action_toReal hd] using h

/-- The compact, ordered and integer-anchored variational construction.
    Unrestricted minimality and the stationary equation are not conclusions
    of this theorem. -/
theorem exists_ordered_balanced_action_minimizer {d : ℝ} (hd : 0 ≤ d) :
    ∃ s : ℤ → ℝ, OrderedBalancedCrossing s ∧
      Summable (balancedActionTerm d s) ∧
      (∀ v : ℤ → ℝ, OrderedBalancedCrossing v → balancedAction d s ≤ balancedAction d v) ∧
      (∑' k, balancedActionTerm d s k) ≤ d/2 ∧
      Filter.Tendsto s Filter.atBot (nhds 1) ∧ Filter.Tendsto s Filter.atTop (nhds 0) := by
  obtain ⟨s,hs,hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    (s := {u : ℤ → ℝ | OrderedBalancedCrossing u})
    ⟨balancedStep,balanced_step_crossing⟩ ordered_balanced_crossings_compact
    ((balanced_action_lowerSemicontinuous d).lowerSemicontinuousOn _)
  have hbound : balancedAction d s ≤ ENNReal.ofReal (d/2) := by
    have h := hmin balanced_step_crossing
    change balancedAction d s ≤ balancedAction d balancedStep at h
    rwa [balanced_step_energy] at h
  have hfinite : balancedAction d s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hsum : Summable (balancedActionTerm d s) := by
    have h := ENNReal.summable_toReal hfinite
    simpa only [ENNReal.toReal_ofReal (balanced_action_term_nonneg hd s _)] using h
  have hreal : (∑' k, balancedActionTerm d s k) ≤ d/2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [balancedAction,ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at h
    simpa only [ENNReal.toReal_ofReal (balanced_action_term_nonneg hd s _),
      ENNReal.toReal_ofReal (show 0 ≤ d/2 by positivity)] using h
  obtain ⟨hleft,hright⟩ := finite_ordered_balanced_action_end_states hd hs hsum
  exact ⟨s,hs,hsum,fun v hv => hmin hv,hreal,hleft,hright⟩

/-- This minimum is global among all nonincreasing connecting profiles;
    the integer crossing anchor imposes no restriction on competitors. -/
theorem exists_ordered_global_balanced_minimizer {d : ℝ} (hd : 0 ≤ d) :
    ∃ s : ℤ → ℝ, OrderedBalancedCrossing s ∧ Summable (balancedActionTerm d s) ∧
      (∑' k, balancedActionTerm d s k) ≤ d/2 ∧
      Filter.Tendsto s Filter.atBot (nhds 1) ∧ Filter.Tendsto s Filter.atTop (nhds 0) ∧
      (∀ v : ℤ → ℝ, (∀ k, 0 ≤ v k ∧ v k ≤ 1) → Antitone v →
        Filter.Tendsto v Filter.atBot (nhds 1) → Filter.Tendsto v Filter.atTop (nhds 0) →
          balancedAction d s ≤ balancedAction d v) := by
  obtain ⟨s,hs,hsum,hmin,hbound,hl,hr⟩ := exists_ordered_balanced_action_minimizer hd
  exact ⟨s,hs,hsum,hbound,hl,hr,fun _ hvr hvm hvl hvrgt =>
    ordered_balanced_minimum_without_anchor hmin hvr hvm hvl hvrgt⟩

end
end Pinning.Lattice
