import Pinning.BalancedUnrestricted

set_option autoImplicit false
noncomputable section
namespace Pinning

open Filter Set Pinning.Lattice

/-- Sequential attainment of the minimum on the increasing crossing class. -/
theorem normalized_minimizing_subsequence {d : ℝ} (hd : 0 ≤ d)
    {m : ENNReal} (hm : m ≠ ⊤)
    (lower : ∀ u, OrderedBalancedCrossing u → Summable (balancedActionTerm d u) →
      m ≤ balancedAction d u)
    {v : ℕ → ℤ → ℝ} (hv : ∀ n, OrderedBalancedCrossing (v n))
    (hseq : Tendsto (fun n => balancedAction d (v n)) atTop (nhds m)) :
    ∃ u, OrderedBalancedCrossing u ∧ balancedAction d u = m ∧
      Tendsto u atBot (nhds 0) ∧ Tendsto u atTop (nhds 1) ∧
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
  obtain ⟨ys, hp, ho, he⟩ := finite_path_monotone_rearrangement xs 0 1 (by norm_num) hx
  exact ⟨ys, hp, ho, (hp.map balancedWell).sum_eq, he⟩

/-- A minimum among finite-energy normalized competitors is already unrestricted
among all finite-energy connections. -/
theorem normalized_minimum_unrestricted {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hmin : ∀ v, OrderedBalancedCrossing v → Summable (balancedActionTerm d v) →
      Tendsto v atBot (nhds 0) → Tendsto v atTop (nhds 1) →
      balancedAction d s ≤ balancedAction d v)
    {u : ℤ → ℝ} (hl : Tendsto u atBot (nhds 0)) (hr : Tendsto u atTop (nhds 1))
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

/-- Definition 3.2 and Lemma 3.3. The same sorted list satisfies both energy
    estimates and, after translation, crosses the threshold for the first time at site 1. -/
theorem sorted_competitor_placement (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    ∃ (ys : List ℝ) (j : ℤ), ys.Perm xs ∧ ys.Pairwise (· ≤ ·) ∧
      (ys.map balancedWell).sum = (xs.map balancedWell).sum ∧
      pathSquaredJumps 0 ys 1 ≤ pathSquaredJumps 0 xs 1 ∧
      let v := fun i => finiteBalancedProfile ys (i+j)
      OrderedBalancedCrossing v ∧ (∀ i, 1/2 ≤ v i ↔ 1 ≤ i) ∧
      Tendsto v atBot (nhds 0) ∧ Tendsto v atTop (nhds 1) := by
  obtain ⟨ys, hp, ho, hw, hj⟩ := sorted_segment xs hx
  have hy : ∀ y ∈ ys, 0 ≤ y ∧ y ≤ 1 := fun y h => hx y (hp.mem_iff.mp h)
  have hm := finite_balanced_profile_monotone hy ho
  obtain ⟨hl, hr⟩ := finite_balanced_profile_end_states ys
  obtain ⟨j, h0, h1⟩ := balanced_connection_crossing hl hr
  let v := fun i => finiteBalancedProfile ys (i+j)
  have hv : OrderedBalancedCrossing v :=
    ⟨fun i => finite_balanced_profile_range hy _, fun _ _ h => hm (by omega),
      by simpa [v] using h0.le, by simpa [v,add_comm] using h1⟩
  have hl' : Tendsto (fun i : ℤ => i+j) atBot atBot :=
    tendsto_atBot.mpr fun k => eventually_atBot.mpr ⟨k-j, fun i hi => by omega⟩
  have hr' : Tendsto (fun i : ℤ => i+j) atTop atTop :=
    tendsto_atTop.mpr fun k => eventually_atTop.mpr ⟨k-j, fun i hi => by omega⟩
  refine ⟨ys,j,hp,ho,hw,hj,hv,?_,hl.comp hl',hr.comp hr'⟩
  intro i
  constructor
  · intro hi
    by_contra hn
    exact (not_lt.mpr hi) (lt_of_le_of_lt (hm (show i+j ≤ j by omega)) h0)
  · intro hi
    exact hv.2.2.2.trans (hv.2.1 hi)

end Pinning
