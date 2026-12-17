import Pinning.ShiftedMonotoneSeeds
import Pinning.FailedConnectionCore

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem failed_incoming_step_ordered_connection {a d : ℝ} (ha : 0 < a)
    (hh : a < 1/2) (hd : 0 < d) {N : ℕ} (hf : ¬ IncomingInvasion a d N) :
    HasOrderedStationaryConnection a d := by
  let beta := (a+1/2)/2
  have hb : 0 < beta := by dsimp [beta]; linarith
  have hbhalf : beta < 1/2 := by dsimp [beta]; linarith
  have hab : a ≤ beta := by dsimp [beta]; linarith
  obtain ⟨Z,hz,hstrict,hm,heq,hl,_⟩ := discrete_monotone_halfline_layer hb hbhalf hd
  have hr : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1 := by
    intro n; cases n with
    | zero => simp [hz]
    | succ n => exact ⟨(hstrict n).1.le,(hstrict n).2.le⟩
  obtain ⟨hs,hLr,hI,_⟩ := shifted_layer_barrier hab hd.le hz hr heq hl N
  apply failed_high_preparation_connection (a:=a) (d:=d) (L:=incomingLayer N Z)
    (P:=incomingStep N) ⟨ha.le,by linarith⟩ hd hLr
    (incoming_layer_cone hz hm hr N) hs hI
    (fun x => ?_) (incoming_layer_below_step hz hr N)
  · intro hinv
    obtain ⟨u,hu,hl⟩ := hinv
    exact hf ⟨u,hu.1,hu.2.1,hu.2.2.1,hu.2.2.2,hl⟩
  · cases x with
    | junction => norm_num [incomingStep]
    | site j n =>
      cases j with
      | incoming => by_cases hn : N ≤ n <;> simp [incomingStep,hn]
      | out₁ => norm_num [incomingStep]
      | out₂ => norm_num [incomingStep]

theorem failed_merging_step_ordered_connection {a d : ℝ} (hh : 1/2 < a)
    (ha : a < 1) (hd : 0 < d) {N1 N2 : ℕ} (hf : ¬ LeftInvasion a d N1 N2) :
    HasOrderedStationaryConnection a d := by
  let beta := (1-a+1/2)/2
  have hb : 0 < beta := by dsimp [beta]; linarith
  have hbhalf : beta < 1/2 := by dsimp [beta]; linarith
  have hab : 1-a ≤ beta := by dsimp [beta]; linarith
  obtain ⟨Z,hz,hstrict,hm,heq,hl,_⟩ := discrete_monotone_halfline_layer hb hbhalf hd
  have hr : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1 := by
    intro n; cases n with
    | zero => simp [hz]
    | succ n => exact ⟨(hstrict n).1.le,(hstrict n).2.le⟩
  let M := max N1 N2
  obtain ⟨hs,hR,hO⟩ := outgoing_layer_subsolution hab hd.le hz hr heq hl M
  let S : Vertex → ℝ := fun x => 1-outgoingLayer M Z x
  have hSr : ∀ x, 0 ≤ S x ∧ S x ≤ 1 := by
    intro x; dsimp [S]; constructor <;> linarith [(hR x).1,(hR x).2]
  have hSs : IsSupersolution a d S := by
    intro x
    change residual a d (fun x => 1-outgoingLayer M Z x) x ≤ 0
    rw [residual_reflection]
    exact neg_nonpos.mpr (hs x)
  have hS0 : Filter.Tendsto (fun n => S (.site .out₁ n)) Filter.atTop (nhds 0) := by
    simpa [S] using (tendsto_const_nhds (x:=(1:ℝ))).sub hO
  apply failed_low_preparation_connection (a:=a) (d:=d) (P:=leftPreparation N1 N2)
    (S:=S) ⟨by linarith,ha.le⟩ hd hSr (reflected_outgoing_layer_cone hz hm hr M)
    hSs hS0 (fun x => ?_)
    (left_preparation_below_reflected_layer hz hr (le_max_left _ _) (le_max_right _ _))
  · intro hinv
    obtain ⟨u,hu,hl⟩ := hinv
    exact hf ⟨u,hu.1,hu.2.1,hu.2.2.1,hu.2.2.2,hl⟩
  · cases x with
    | junction => norm_num [leftPreparation]
    | site j n =>
      cases j with
      | incoming => norm_num [leftPreparation]
      | out₁ => by_cases hn : N1 ≤ n <;> simp [leftPreparation,hn]
      | out₂ => by_cases hn : N2 ≤ n <;> simp [leftPreparation,hn]

theorem above_incoming_threshold_below_half_connection {a d : ℝ} (ha : 0 < a)
    (hh : a < 1/2) (hd : 0 < d) (ht : incomingThreshold d < a) :
    HasOrderedStationaryConnection a d := by
  have hfail : ∃ N : ℕ, ¬ IncomingInvasion a d N := by
    by_contra h
    push Not at h
    exact (not_le_of_gt ht) (incomingThreshold_ge_invading ha (by linarith) h)
  obtain ⟨N,hN⟩ := hfail
  exact failed_incoming_step_ordered_connection ha hh hd hN

theorem below_merging_threshold_above_half_connection {a d : ℝ} (hh : 1/2 < a)
    (ha : a < 1) (hd : 0 < d) (ht : a < mergingThreshold d) :
    HasOrderedStationaryConnection a d := by
  have hfail : ∃ N1 N2 : ℕ, ¬ LeftInvasion a d N1 N2 := by
    by_contra h
    push Not at h
    exact (not_le_of_gt ht) (mergingThreshold_le_invading (by linarith) ha h)
  obtain ⟨N1,N2,hN⟩ := hfail
  exact failed_merging_step_ordered_connection hh ha hd hN

/-- Both alternatives of the actual failed-preparation lemma, with all
    evolution, seed, initial-order and constant-limit obligations discharged. -/
theorem failed_preparation_ordered_connection {a d : ℝ} (hd : 0 < d)
    (ht : (incomingThreshold d < a ∧ a < 1/2) ∨ (1/2 < a ∧ a < mergingThreshold d)) :
    HasOrderedStationaryConnection a d := by
  rcases ht with h | h
  · exact above_incoming_threshold_below_half_connection
      ((incomingThreshold_nonneg d).trans_lt h.1) h.2 hd h.1
  · exact below_merging_threshold_above_half_connection h.1
      (h.2.trans_le (mergingThreshold_le_one d)) hd h.2

end
end Pinning.Lattice
