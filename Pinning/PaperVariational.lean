import Junction.OrderedBalancedMinimizer
import Junction.BalancedRearrangement
import Junction.BalancedUnrestricted

open Filter Set Junction
namespace PinningNote

/-- Sequential attainment in the closed crossing class, written for the complemented profile. -/
theorem normalized_minimizing_subsequence {d : ℝ} (hd : 0 ≤ d)
    {m : ENNReal} (hm : m ≠ ⊤)
    (lower : ∀ u, OrderedBalancedCrossing u → Summable (balancedActionTerm d u) →
      m ≤ balancedAction d u)
    {v : ℕ → ℤ → ℝ} (hv : ∀ n, OrderedBalancedCrossing (v n))
    (hseq : Tendsto (fun n => balancedAction d (v n)) atTop (nhds m)) :
    ∃ u, OrderedBalancedCrossing u ∧ balancedAction d u = m ∧
      Tendsto u atBot (nhds 1) ∧ Tendsto u atTop (nhds 0) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (v ∘ φ) atTop (nhds u) := by
  obtain ⟨u, hu, φ, hφ, hlim⟩ := ordered_balanced_crossings_compact.tendsto_subseq hv
  have he : balancedAction d u ≤ m := by
    by_contra! h
    obtain ⟨b, hb, hb'⟩ := exists_between h
    have h₁ := hlim.eventually (balanced_action_lowerSemicontinuous d u b hb')
    have h₂ := (hseq.comp hφ.tendsto_atTop).eventually (eventually_lt_nhds hb)
    obtain ⟨n, hn₁, hn₂⟩ := (h₁.and h₂).exists
    exact (lt_asymm hn₁ hn₂)
  have hsum : Summable (balancedActionTerm d u) := by
    have h := ENNReal.summable_toReal (ne_top_of_le_ne_top hm he)
    simpa only [ENNReal.toReal_ofReal (balanced_action_term_nonneg hd u _)] using h
  obtain ⟨hl, hr⟩ := finite_ordered_balanced_action_end_states hd hu hsum
  exact ⟨u, hu, le_antisymm he (lower u hu hsum), hl, hr, φ, hφ, hlim⟩

/-- Sorting with endpoints 0 and 1 preserves the potential sum and reduces squared jumps. -/
theorem sorted_segment (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    ∃ ys : List ℝ, ys.Perm xs ∧ ys.Pairwise (· ≤ ·) ∧
      (ys.map balancedWell).sum = (xs.map balancedWell).sum ∧
      pathSquaredJumps 0 ys 1 ≤ pathSquaredJumps 0 xs 1 := by
  obtain ⟨zs, hp, ho, he⟩ := finite_path_monotone_rearrangement xs.reverse 1 0
    (by norm_num) (by simpa using hx)
  refine ⟨zs.reverse, ?_, ?_, ?_, ?_⟩
  · exact zs.reverse_perm.trans (hp.trans xs.reverse_perm)
  · simpa [List.pairwise_reverse] using ho
  · exact ((zs.reverse_perm.trans (hp.trans xs.reverse_perm)).map balancedWell).sum_eq
  · simpa only [path_squared_jumps_reverse, List.reverse_reverse] using
      (show pathSquaredJumps 0 zs.reverse 1 ≤ pathSquaredJumps 1 xs.reverse 0 by
        rwa [path_squared_jumps_reverse])

/-- A minimum among finite-energy normalized competitors is already unrestricted
among all finite-energy connections. We use the library's decreasing orientation. -/
theorem normalized_minimum_unrestricted {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hmin : ∀ v, OrderedBalancedCrossing v → Summable (balancedActionTerm d v) →
      Tendsto v atBot (nhds 1) → Tendsto v atTop (nhds 0) →
      balancedAction d s ≤ balancedAction d v)
    {u : ℤ → ℝ} (hl : Tendsto u atBot (nhds 1)) (hr : Tendsto u atTop (nhds 0))
    (hu : Summable (balancedActionTerm d u)) :
    (∑' k, balancedActionTerm d s k) ≤ ∑' k, balancedActionTerm d u k := by
  have normalized (v : ℤ → ℝ) (hv : OrderedBalancedCrossing v) :
      balancedAction d s ≤ balancedAction d v := by
    by_cases h : balancedAction d v = ⊤
    · simp [h]
    have hs : Summable (balancedActionTerm d v) := by
      simpa only [ENNReal.toReal_ofReal (balanced_action_term_nonneg hd v _)]
        using ENNReal.summable_toReal h
    obtain ⟨hlv,hrv⟩ := finite_ordered_balanced_action_end_states hd hv hs
    exact hmin v hv hs hlv hrv
  apply ordered_balanced_minimum_unrestricted hd _ hl hr hu
  intro v hv hm hlv hrv hs
  exact ordered_balanced_real_action_minimum hd normalized hv hm hlv hrv hs

end PinningNote
