import Pinning.StaticClippedSeeds
import Pinning.ConnectionInterpolation
import Pinning.ConnectionCompactness

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem lattice_connection_junction_barrier {a d : ℝ} (hd : 0 ≤ d)
    (h : HasOrderedLatticeConnection a d) : ∃ U, IsConnectionBarrier a d U := by
  obtain ⟨v,hr,hs,hm,hi,ho⟩ := h
  let U := junctionFromLine v
  have hc : InSpatialCone U := line_antitone_junction_cone hm
  have hUr : ∀ x, 0 ≤ U x ∧ U x ≤ 1 := by
    intro x
    cases x with
    | junction => exact hr 0
    | site j n => cases j <;> exact hr _
  have hUs : IsSupersolution a d U := by
    intro x
    cases x with
    | junction =>
      have hh := signed_hub_residual a d hc.1
      have he : signedProfile U=v := signed_junction_from_line v
      rw [he,hs 0] at hh
      have hp : 0 ≤ d*(U .junction-U (.site .out₁ 0)) :=
        mul_nonneg hd (sub_nonneg.mpr (sub_nonpos.mp (hc.2 .junction)))
      linarith
    | site j n =>
      cases j with
      | incoming =>
        have he := signed_negative_residual a d U n
        rw [signed_junction_from_line,hs] at he
        exact le_of_eq he.symm
      | out₁ =>
        have he := signed_positive_residual a d U n
        rw [signed_junction_from_line,hs] at he
        exact le_of_eq he.symm
      | out₂ =>
        have he : residual a d U (.site .out₂ n)=residual a d U (.site .out₁ n) := by
          cases n <;> rfl
        rw [he,← signed_positive_residual,signed_junction_from_line,hs]
  have hUI : Filter.Tendsto (fun n => U (.site .incoming n)) Filter.atTop (nhds 1) := by
    exact hi.comp (Filter.tendsto_add_atTop_nat 1)
  have hUO : Filter.Tendsto (fun n => U (.site .out₁ n)) Filter.atTop (nhds 0) := by
    exact ho.comp (Filter.tendsto_add_atTop_nat 1)
  exact ⟨U,hUs,hUr,hUI,hUO,hUO⟩

/-- At sub-balance detuning, clipping removes the need for matching
    geometric deficits between two profiles with limit one. -/
theorem below_half_barrier_has_ordered_connection {a d : ℝ} {U : Vertex → ℝ}
    (ha : 0 < a) (hh : a < 1/2) (hd : 0 < d) (hU : IsConnectionBarrier a d U) :
    HasOrderedStationaryConnection a d := by
  let beta := (a+1/2)/2
  have hb : 0 < beta := by dsimp [beta]; linarith
  have hbhalf : beta < 1/2 := by dsimp [beta]; linarith
  have hab : a < beta := by dsimp [beta]; linarith
  have ha1 : a < 1 := by linarith
  obtain ⟨Z,hz,hstrict,hm,heq,hl,_⟩ := discrete_monotone_halfline_layer hb hbhalf hd
  have hZ : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1 := by
    intro n; cases n with
    | zero => simp [hz]
    | succ n => exact ⟨(hstrict n).1.le,(hstrict n).2.le⟩
  let e := clippingAllowance a beta
  obtain ⟨he,hgap,heA,heOne,hheight⟩ := clipping_allowance_properties ha hab ha1
  have he1 : e < 1 := by dsimp [e]; linarith
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    (hU.2.2.1.eventually (eventually_gt_nhds (show 1-e < 1 by linarith)))
  obtain ⟨hs,hLr,hI,_⟩ := shifted_layer_barrier (le_rfl : beta ≤ beta) hd.le hz hZ heq hl N
  let V := lowerClip (incomingLayer N Z) e
  have hVr := static_lower_clip_bounds he1.le hLr
  have hVs := static_lower_clip_subsolution ha hab ha1 hd.le he.le le_rfl hLr hs
  have hVc := lower_clip_spatial_cone (e:=e) (incoming_layer_cone hz hm hZ N)
  have hVI := lower_clip_arm_limit he1.le hI
  have hVz (x : Vertex) (hx : incomingLayer N Z x=0) : V x=0 := by
    change max 0 (incomingLayer N Z x-e)=0
    rw [hx]
    exact max_eq_left (by linarith)
  have hVU : ∀ x, V x ≤ U x := by
    intro x
    cases x with
    | junction => rw [hVz .junction rfl]; exact (hU.2.1 .junction).1
    | site j n =>
      cases j with
      | incoming =>
        by_cases hn : N ≤ n
        · exact (hVr _).2.trans (hN n hn).le
        · have hzero : incomingLayer N Z (.site .incoming n)=0 := by
            change shiftLayer N Z (n+1)=0
            exact ite_eq_left (show n+1 ≤ N by omega)
          rw [hVz _ hzero]
          exact (hU.2.1 (.site .incoming n)).1
      | out₁ => rw [hVz _ rfl]; exact (hU.2.1 (.site .out₁ n)).1
      | out₂ => rw [hVz _ rfl]; exact (hU.2.1 (.site .out₂ n)).1
  exact ordered_seed_below_connection (H:=1-e) ⟨ha.le,ha1.le⟩ hd (by linarith)
    (fun x => ⟨(hVr x).1,(hVr x).2.trans (by linarith)⟩) hVc hVs hU hVU hVI

/-- Entire manuscript lattice-front recovery lemma, with all profile and
    actual stationary-limit obligations discharged. -/
theorem lattice_connection_recovery_below_half {a d : ℝ}
    (ha : 0 < a) (hh : a < 1/2) (hd : 0 < d) (h : HasOrderedLatticeConnection a d) :
    HasOrderedStationaryConnection a d := by
  obtain ⟨U,hU⟩ := lattice_connection_junction_barrier hd.le h
  exact below_half_barrier_has_ordered_connection ha hh hd hU

end
end Pinning.Lattice
