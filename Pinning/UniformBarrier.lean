import Pinning.BlockingCoreCover
import Pinning.SampledTable
import Pinning.InvasionThresholds

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem uniform_right_connection_barrier {astar d : ℝ}
    (hastar : astar ∈ Set.Icc 0 (1/2)) (hroot : thresholdQ astar=0) (hd : 0<d) :
    ∃ U : Vertex → ℝ, IsConnectionBarrier (2/5) d U := by
  by_cases hsmall : d≤1/25
  · exact ⟨_,small_diffusion_barrier (a:=2/5) (by norm_num) (by norm_num) hd
      (by norm_num; exact hsmall)⟩
  · by_cases hlarge : 595≤d
    · have hb : astar < (39/100:ℝ) := by linarith [(critical_root_bracket hastar hroot).2]
      have hbase := sampled_barrier_from_critical_root hastar hroot hb (by norm_num)
        (by norm_num : (39/100:ℝ)<79/200) (sampled_table_row1.trans hlarge)
      exact ⟨_,supersolution_larger_detuning (by norm_num : (79/200:ℝ)≤2/5)
        hbase.1 hbase.2.1,hbase.2⟩
    · exact blocking_core_range_barrier (le_of_not_ge hsmall) (le_of_not_ge hlarge)

theorem barrier_excludes_all_preparations {a c d : ℝ} {U : Vertex → ℝ}
    (hc : 0<c) (hca : c<a) (haone : a<1) (hd : 0<d)
    (hU : IsConnectionBarrier c d U) : ¬(∀ N : ℕ, IncomingInvasion a d N) := by
  obtain ⟨e₀,he₀,hLift⟩ := lifting_lemma hc hca haone hd hU
  let e := min e₀ (1/2)
  have he : 0<e := lt_min he₀ (by norm_num)
  have hemax : e≤e₀ := min_le_left _ _
  have heone : e<1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨hsup,hVr,⟨N,hsat⟩,hO,_⟩ := hLift e he hemax
  intro hprop
  obtain ⟨u,hui,hc',hr,hODE,hlim⟩ := hprop N
  have hi := step_domination_from_saturation (fun x => (hVr x).1) hsat N le_rfl
  rw [← hui] at hi
  have hbound := solution_below_supersolution (hc.trans hca).le haone.le hd.le
    hc' hODE hr hVr hsup hi
  exact upper_tail_excludes_invasion heone hbound hO hlim

def RightBlockedPreparation (a d : ℝ) (M R : ℕ) : Prop :=
  ∃ u : ℝ → Vertex → ℝ, u 0=incomingStep M ∧
    (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
    (∀ x t, 0≤t → 0≤u t x ∧ u t x≤1) ∧
    (∀ x t, 0<t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) ∧
    (∀ t, 0≤t → ∀ n≥R, u t (.site .out₁ n)≤1/2 ∧ u t (.site .out₂ n)≤1/2)

theorem connection_barrier_has_right_blocked_preparations {a c d : ℝ} {U : Vertex → ℝ}
    (hc : 0<c) (hca : c<a) (haone : a<1) (hd : 0<d)
    (hU : IsConnectionBarrier c d U) :
    ∃ N R : ℕ, ∀ M≥N, RightBlockedPreparation a d M R := by
  obtain ⟨e₀,he₀,hLift⟩ := lifting_lemma hc hca haone hd hU
  let e := min e₀ (1/4)
  have he : 0<e := lt_min he₀ (by norm_num)
  have hemax : e≤e₀ := min_le_left _ _
  have hehalf : e<1/2 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨hsup,hVr,⟨N,hsat⟩,hO₁,hO₂⟩ := hLift e he hemax
  obtain ⟨R1,hR1⟩ := Filter.eventually_atTop.mp (hO₁.eventually (eventually_lt_nhds hehalf))
  obtain ⟨R2,hR2⟩ := Filter.eventually_atTop.mp (hO₂.eventually (eventually_lt_nhds hehalf))
  refine ⟨N,max R1 R2,?_⟩
  intro M hM
  have hstep : ∀ x, 0 ≤ incomingStep M x ∧ incomingStep M x ≤ 1 := by
    intro x
    cases x with
    | junction => norm_num [incomingStep]
    | site j n =>
      cases j with
      | incoming => simp only [incomingStep]; split <;> norm_num
      | out₁ => norm_num [incomingStep]
      | out₂ => norm_num [incomingStep]
  have ha₀ : 0<a := hc.trans hca
  obtain ⟨u,hui,hc',hr,hODE⟩ := exists_global_junction_orbit ⟨ha₀.le,haone.le⟩ hd.le hstep
  have hi := step_domination_from_saturation (fun x => (hVr x).1) hsat M hM
  rw [← hui] at hi
  have hbound := solution_below_supersolution ha₀.le haone.le hd.le hc' hODE hr hVr hsup hi
  refine ⟨u,hui,hc',hr,hODE,?_⟩
  intro t ht n hn
  exact ⟨(hbound _ t ht).trans (hR1 n ((le_max_left _ _).trans hn)).le,
    (hbound _ t ht).trans (hR2 n ((le_max_right _ _).trans hn)).le⟩

theorem actual_uniform_right_blocking {astar a d : ℝ}
    (hastar : astar ∈ Set.Icc 0 (1/2)) (hroot : thresholdQ astar=0)
    (ha : (2/5:ℝ)<a) (haone : a<1) (hd : 0<d) :
    ∃ N R : ℕ, ∀ M≥N, RightBlockedPreparation a d M R := by
  obtain ⟨U,hU⟩ := uniform_right_connection_barrier hastar hroot hd
  exact connection_barrier_has_right_blocked_preparations (by norm_num) ha haone hd hU

theorem actual_uniform_threshold_bounds {astar d : ℝ}
    (hastar : astar ∈ Set.Icc 0 (1/2)) (hroot : thresholdQ astar=0) (hd : 0<d) :
    incomingThreshold d ≤ 2/5 ∧ 1/2 ≤ mergingThreshold d ∧
      (1/10:ℝ) ≤ mergingThreshold d-incomingThreshold d := by
  obtain ⟨U,hU⟩ := uniform_right_connection_barrier hastar hroot hd
  have hr : incomingThreshold d≤2/5 := by
    apply rightThreshold_le (by norm_num)
    intro a _ haone habig
    exact barrier_excludes_all_preparations (by norm_num) habig haone hd hU
  have hl := mergingThreshold_ge_half hd
  exact ⟨hr,hl,by linarith⟩

theorem actual_full_small_width_bound {astar d : ℝ}
    (hastar : astar ∈ Set.Icc 0 (1/2)) (hroot : thresholdQ astar=0) (hd : 0<d) :
    max (1/10) (1-4*Real.sqrt d) ≤ mergingThreshold d-incomingThreshold d :=
  max_le (actual_uniform_threshold_bounds hastar hroot hd).2.2 (actual_small_width_bound hd)

theorem actual_full_width_envelope {astar : ℝ}
    (hastar : astar ∈ Set.Icc 0 (1/2)) (hroot : thresholdQ astar=0) :
    1/10 ≤ sInf ((fun d => mergingThreshold d-incomingThreshold d) '' Set.Ioi 0) ∧
      sInf ((fun d => mergingThreshold d-incomingThreshold d) '' Set.Ioi 0) ≤ 1/2-astar :=
  optimal_width_envelope (fun _ hd => (actual_uniform_threshold_bounds hastar hroot hd).2.2)
    (actual_width_large_limit hastar hroot)

end
end Pinning.Lattice
