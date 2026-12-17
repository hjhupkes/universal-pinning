import Pinning.MergingPropagation
import Pinning.Thresholds
import Pinning.SampledBlocking
import Pinning.MergingSmall

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def incomingThreshold (d : ℝ) := rightThreshold (fun a => ∀ N : ℕ, IncomingInvasion a d N)
def mergingThreshold (d : ℝ) := leftThreshold (fun a => ∀ N1 N2 : ℕ, LeftInvasion a d N1 N2)

theorem incomingThreshold_ge_invading {a d : ℝ} (ha : 0 < a) (haone : a < 1)
    (h : ∀ N : ℕ, IncomingInvasion a d N) : a ≤ incomingThreshold d := by
  apply le_csSup (a:=a) (s:=insert 0 {a : ℝ | 0<a ∧ a<1 ∧ ∀ N : ℕ, IncomingInvasion a d N})
  · refine ⟨1,?_⟩
    intro x hx
    rcases hx with rfl | hx
    · norm_num
    · exact hx.2.1.le
  · exact Set.mem_insert_of_mem _ ⟨ha,haone,h⟩

theorem mergingThreshold_le_invading {a d : ℝ} (ha : 0 < a) (haone : a < 1)
    (h : ∀ N1 N2 : ℕ, LeftInvasion a d N1 N2) : mergingThreshold d ≤ a := by
  apply csInf_le (s:=insert 1 {a : ℝ | 0<a ∧ a<1 ∧ ∀ N1 N2 : ℕ, LeftInvasion a d N1 N2})
  · refine ⟨0,?_⟩
    intro x hx
    rcases hx with rfl | hx
    · norm_num
    · exact hx.1.le
  · exact Set.mem_insert_of_mem _ ⟨ha,haone,h⟩

theorem mergingThreshold_ge_half {d : ℝ} (hd : 0 < d) : 1/2 ≤ mergingThreshold d := by
  apply le_leftThreshold (by norm_num)
  intro a ha _ hahalf hprop
  obtain ⟨u,hui,hc,hr,hODE,hlim⟩ := hprop 0 0
  exact (leftward_classical_blocking ha hahalf hd hc hODE hr 0 0
    (fun x => congrFun hui x)).2 hlim

theorem sampled_incomingThreshold_upper {astar A : ℝ}
    (hastar : astar ∈ Set.Icc 0 (1/2)) (hroot : thresholdQ astar=0)
    (hA : astar < A) (hAhalf : A < 1/2) :
    ∃ D : ℝ, 0 < D ∧ ∀ d ≥ D, incomingThreshold d ≤ A := by
  let b := (2*astar+A)/3
  let c := (astar+2*A)/3
  have hb : astar < b := by dsimp [b]; linarith
  have hbc : b < c := by dsimp [b,c]; linarith
  have hcA : c < A := by dsimp [c]; linarith
  refine ⟨sampleD b c,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro d hd
  have hd₀ : 0 < d := lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
    ((le_max_left _ _).trans hd)
  obtain ⟨e,he,hehalf,hV⟩ := sampled_strip_lift hastar hroot hb hbc hcA hAhalf hd
  obtain ⟨V,hVr,hVa,⟨N,hi⟩,hO,_⟩ := hV e he le_rfl
  apply rightThreshold_le (hastar.1.trans hA.le)
  intro a ha haone hAa hprop
  obtain ⟨u,hui,hc,hr,hODE,hlim⟩ := hprop N
  have hinit : ∀ x, u 0 x ≤ V x := by rw [hui]; exact hi N le_rfl
  have hsup := supersolution_larger_detuning hAa.le (hVa A ⟨le_rfl,hAhalf.le⟩) hVr
  have hbound := solution_below_supersolution ha.le haone.le hd₀.le hc hODE hr hVr hsup hinit
  exact upper_tail_excludes_invasion (by linarith) hbound hO hlim

theorem incomingThreshold_large_limit {astar : ℝ}
    (hastar : astar ∈ Set.Icc 0 (1/2)) (hroot : thresholdQ astar=0) :
    Filter.Tendsto incomingThreshold Filter.atTop (nhds astar) := by
  have hbracket := critical_root_bracket hastar hroot
  have hast₀ : 0 < astar := by linarith [hbracket.1]
  have hasthalf : astar < 1/2 := by linarith [hbracket.2]
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  let B := astar-min (astar/2) (eps/2)
  let A := astar+min ((1/2-astar)/2) (eps/2)
  have hB₀ : 0 < B := by dsimp [B]; linarith [min_le_left (astar/2) (eps/2)]
  have hB : B < astar := by
    have hm : 0 < min (astar/2) (eps/2) := lt_min (by linarith) (by linarith)
    dsimp [B]; linarith
  have hA : astar < A := by
    have hm : 0 < min ((1/2-astar)/2) (eps/2) := lt_min (by linarith) (by linarith)
    dsimp [A]; linarith
  have hAhalf : A < 1/2 := by
    dsimp [A]; linarith [min_le_left ((1/2-astar)/2) (eps/2)]
  obtain ⟨D1,_,hprop⟩ := broad_below_critical_propagation hastar hroot hB₀ hB
  obtain ⟨D2,_,hblock⟩ := sampled_incomingThreshold_upper hastar hroot hA hAhalf
  refine ⟨max D1 D2,?_⟩
  intro d hd
  have hlo := incomingThreshold_ge_invading hB₀ (show B < 1 by linarith)
    (hprop d ((le_max_left _ _).trans hd))
  have hhi := hblock d ((le_max_right _ _).trans hd)
  rw [Real.dist_eq,abs_lt]
  constructor
  · have h := min_le_right (astar/2) (eps/2)
    dsimp [B] at hlo
    linarith
  · have h := min_le_right ((1/2-astar)/2) (eps/2)
    dsimp [A] at hhi
    linarith

theorem mergingThreshold_large_limit :
    Filter.Tendsto mergingThreshold Filter.atTop (nhds (1/2)) := by
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  let A := (1/2:ℝ)+min (1/4) (eps/2)
  have hA : 1/2 < A := by
    have hm : 0 < min (1/4:ℝ) (eps/2) := lt_min (by norm_num) (by linarith)
    dsimp [A]; linarith
  have hAone : A < 1 := by dsimp [A]; linarith [min_le_left (1/4:ℝ) (eps/2)]
  obtain ⟨D,hD,hprop⟩ := merging_uniform_above_half hA hAone
  refine ⟨D,?_⟩
  intro d hd
  have hlo := mergingThreshold_ge_half (hD.trans_le hd)
  have hhi := mergingThreshold_le_invading (show 0 < A by linarith) hAone
    (hprop d hd A ⟨le_rfl,hAone⟩)
  rw [Real.dist_eq,abs_lt]
  constructor
  · linarith
  · have h := min_le_right (1/4:ℝ) (eps/2)
    dsimp [A] at hhi
    linarith

theorem actual_width_large_limit {astar : ℝ}
    (hastar : astar ∈ Set.Icc 0 (1/2)) (hroot : thresholdQ astar=0) :
    Filter.Tendsto (fun d => mergingThreshold d-incomingThreshold d)
      Filter.atTop (nhds (1/2-astar)) :=
  width_limit (incomingThreshold_large_limit hastar hroot) mergingThreshold_large_limit

theorem incomingThreshold_nonneg (d : ℝ) : 0 ≤ incomingThreshold d := by
  apply le_csSup (s:=insert 0 {a : ℝ | 0<a ∧ a<1 ∧ ∀ N : ℕ, IncomingInvasion a d N})
  · refine ⟨1,?_⟩
    intro x hx
    rcases hx with rfl | hx
    · norm_num
    · exact hx.2.1.le
  · exact Set.mem_insert _ _

theorem mergingThreshold_le_one (d : ℝ) : mergingThreshold d ≤ 1 := by
  apply csInf_le (s:=insert 1 {a : ℝ | 0<a ∧ a<1 ∧ ∀ N1 N2 : ℕ, LeftInvasion a d N1 N2})
  · refine ⟨0,?_⟩
    intro x hx
    rcases hx with rfl | hx
    · norm_num
    · exact hx.1.le
  · exact Set.mem_insert _ _

theorem incomingThreshold_le_one (d : ℝ) : incomingThreshold d ≤ 1 := by
  apply rightThreshold_le zero_le_one
  intro a _ ha haone _
  linarith

theorem incomingThreshold_small_bound {d : ℝ} (hd : 0 < d) :
    incomingThreshold d ≤ 2*Real.sqrt d := by
  apply rightThreshold_le (by positivity)
  intro a ha haone hbig hprop
  have hsmall := small_corner_square hd.le hbig.le
  have hU := small_diffusion_barrier ha haone hd hsmall
  obtain ⟨u,hui,hc,hr,hODE,hlim⟩ := hprop 0
  have hi := step_domination_from_saturation (fun x => (hU.2.1 x).1)
    (N:=0) (fun _ _ => rfl) 0 le_rfl
  rw [← hui] at hi
  have hbound := solution_below_supersolution ha.le haone.le hd.le hc hODE hr hU.2.1 hU.1 hi
  exact upper_tail_excludes_invasion (by norm_num : (0:ℝ)<1) hbound hU.2.2.2.1 hlim

theorem mergingThreshold_small_bound {d : ℝ} (hd : 0 < d) :
    1-2*Real.sqrt d ≤ mergingThreshold d := by
  apply le_leftThreshold (by have := Real.sqrt_nonneg d; linarith)
  intro a ha haone hsmall hprop
  have hs := small_corner_square hd.le (show 2*Real.sqrt d ≤ 1-a by linarith)
  obtain ⟨u,hui,hc,hr,hODE,hlim⟩ := hprop 0 0
  exact (merging_small_classical_blocking ha haone hd hs hc hODE hr 0 0 hui).2.2 hlim

theorem actual_small_width_bound {d : ℝ} (hd : 0 < d) :
    1-4*Real.sqrt d ≤ mergingThreshold d-incomingThreshold d := by
  linarith [incomingThreshold_small_bound hd,mergingThreshold_small_bound hd]

theorem incomingThreshold_small_limit :
    Filter.Tendsto incomingThreshold (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hs : Filter.Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds (0:ℝ)) := by
    simpa using (Real.continuous_sqrt.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hh : Filter.Tendsto (fun d : ℝ => 2*Real.sqrt d)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by simpa using hs.const_mul 2
  have hp : ∀ᶠ d : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < d := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Filter.Eventually.of_forall incomingThreshold_nonneg)
    (hp.mono fun _ hd => incomingThreshold_small_bound hd)

theorem mergingThreshold_small_limit :
    Filter.Tendsto mergingThreshold (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hs : Filter.Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds (0:ℝ)) := by
    simpa using (Real.continuous_sqrt.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hl : Filter.Tendsto (fun d : ℝ => 1-2*Real.sqrt d)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (hs.const_mul 2)
  have hp : ∀ᶠ d : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < d := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (hp.mono fun _ hd => mergingThreshold_small_bound hd)
    (Filter.Eventually.of_forall mergingThreshold_le_one)

theorem actual_width_inf_upper {astar : ℝ}
    (hastar : astar ∈ Set.Icc 0 (1/2)) (hroot : thresholdQ astar=0) :
    sInf ((fun d => mergingThreshold d-incomingThreshold d) '' Set.Ioi 0) ≤ 1/2-astar := by
  have hbdd : BddBelow ((fun d => mergingThreshold d-incomingThreshold d) '' Set.Ioi 0) := by
    refine ⟨-1/2,?_⟩
    rintro _ ⟨d,hd,rfl⟩
    linarith [mergingThreshold_ge_half hd,incomingThreshold_le_one d]
  apply ge_of_tendsto (actual_width_large_limit hastar hroot)
  exact Filter.eventually_atTop.mpr ⟨1,fun d hd =>
    csInf_le hbdd ⟨d,show 0 < d by linarith,rfl⟩⟩

end
end Pinning.Lattice
