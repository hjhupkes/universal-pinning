import Pinning.LatticeConnectionRecovery
import Pinning.NondegenerateThresholds
import Pinning.RightContinuation

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- A lattice front at a larger detuning supplies a clipped incoming seed
    below any connection-shaped supersolution at the target detuning. -/
theorem larger_lattice_front_below_barrier {a b d : ℝ} {U : Vertex → ℝ}
    (ha : 0 < a) (hab : a < b) (hb1 : b < 1) (hd : 0 < d)
    (hU : IsConnectionBarrier a d U) (hb : HasOrderedLatticeConnection b d) :
    HasOrderedStationaryConnection a d := by
  obtain ⟨s,hsr,hss,hsm,hsI,hsO⟩ := hb
  have ha1 : a < 1 := hab.trans hb1
  let e := clippingAllowance a b
  obtain ⟨he,hgap,heA,heOne,hheight⟩ := clipping_allowance_properties ha hab ha1
  have he1 : e < 1 := by dsimp [e]; linarith
  let v := clippedLine s e
  have hvr : ∀ k, 0 ≤ v k ∧ v k ≤ 1-e := clipped_line_bounds hsr he1.le
  have hvs : ∀ k, 0 ≤ lineResidual a d v k := clipped_line_subsolution
    ha hab ha1 hd.le he.le le_rfl hsr (fun k => (hss k).ge)
  have hvz : ∃ J : ℕ, ∀ k : ℤ, (J:ℤ) ≤ k → v k=0 := by
    obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp (hsO.eventually (eventually_lt_nhds he))
    refine ⟨J,fun k hk => max_eq_left ?_⟩
    have h := hsm hk
    have hj := hJ J le_rfl
    linarith
  have hvI : Filter.Tendsto (fun n => v (-((n+1:ℕ):ℤ))) Filter.atTop (nhds (1-e)) := by
    have hi := hsI.comp (Filter.tendsto_add_atTop_nat 1)
    have hz : Filter.Tendsto (fun _ : ℕ => (0:ℝ)) Filter.atTop (nhds 0) := tendsto_const_nhds
    simpa only [v,clippedLine,Function.comp_def,max_eq_right (sub_nonneg.mpr he1.le)] using
      hz.max (hi.sub_const e)
  obtain ⟨L,hLs,hLr,hLc,hLU,hLI⟩ := translated_line_seed hd.le
    (show 1-e < 1 by linarith) hvr (clipped_line_antitone hsm) hvs hvz hvI
    (fun x => (hU.2.1 x).1) hU.2.2.1
  exact ordered_seed_below_connection ⟨ha.le,ha1.le⟩ hd (by linarith : 0 < 1-e)
    (fun x => ⟨(hLr x).1,(hLr x).2.trans (by linarith)⟩) hLc hLs hU hLU hLI

/-- An explicit earlier sub-balance connection is an upper barrier at every
    parameter at or above balance. No balanced lattice front is needed. -/
theorem balanced_and_larger_connection_barrier {a d : ℝ}
    (hd : 0 < d) (ha : 1/2 ≤ a) : ∃ U, IsConnectionBarrier a d U := by
  let c : ℝ := (incomingThreshold d+1/2)/2
  have hb := full_uniform_threshold_separation hd
  have hc0 : 0 < c := by dsimp [c]; linarith [hb.1]
  have hch : c < 1/2 := by dsimp [c]; linarith [hb.2.1]
  have htc : incomingThreshold d < c := by dsimp [c]; linarith [hb.2.1]
  obtain ⟨U,hU,_⟩ := above_incoming_threshold_below_half_connection hc0 hch hd htc
  exact ⟨U,connection_barrier_larger_detuning (by linarith : c ≤ a) hU.2⟩

/-- One supplied superbalanced lattice front suffices for every target
    parameter from balance up to that front's detuning. -/
theorem single_superbalanced_front_junction_interval {b d : ℝ}
    (hd : 0 < d) (hb0 : 1/2 < b) (hb1 : b < 1)
    (hb : HasOrderedLatticeConnection b d) :
    ∀ a : ℝ, 1/2 ≤ a → a < b → HasOrderedStationaryConnection a d := by
  intro a ha hab
  obtain ⟨U,hU⟩ := balanced_and_larger_connection_barrier hd ha
  exact larger_lattice_front_below_barrier (by linarith) hab hb1 hd hU hb

/-- Entire merging-balance proposition under one explicit lattice-front
    hypothesis, with a concrete positive interval length. -/
theorem single_superbalanced_front_strict_merging {b d : ℝ}
    (hd : 0 < d) (hb0 : 1/2 < b) (hb1 : b < 1)
    (hb : HasOrderedLatticeConnection b d) :
    0 < (b-1/2)/2 ∧
    (∀ a : ℝ, 1/2 ≤ a → a ≤ 1/2+(b-1/2)/2 → HasOrderedStationaryConnection a d) ∧
    1/2+(b-1/2)/2 ≤ mergingThreshold d ∧
    1/2 < mergingThreshold d ∧ mergingThreshold d < 1 := by
  have hdelta : 0 < (b-1/2)/2 := by linarith
  have hconn := single_superbalanced_front_junction_interval hd hb0 hb1 hb
  have hcap : 1/2+(b-1/2)/2 < b := by linarith
  obtain ⟨W,hW,_⟩ := hconn (1/2+(b-1/2)/2) (by linarith) hcap
  have hbound := (stationary_connection_threshold_localization
    (by linarith : 0 < 1/2+(b-1/2)/2) (hcap.trans hb1) hd hW).2.2.2
  exact ⟨hdelta,fun a ha ha' => hconn a ha (ha'.trans_lt hcap),hbound,
    by linarith,merging_threshold_strictly_below_one hd⟩

/-- The ordinary-lattice pinning lemma remains an explicit hypothesis.
    Its right half alone discharges the transfer. -/
theorem lattice_pinning_neighborhood_strict_merging {d eta : ℝ}
    (hd : 0 < d) (heta0 : 0 < eta) (heta1 : eta < 1/2)
    (hfront : ∀ b : ℝ, |b-1/2| < eta → HasOrderedLatticeConnection b d) :
    0 < eta/4 ∧
    (∀ a : ℝ, 1/2 ≤ a → a ≤ 1/2+eta/4 → HasOrderedStationaryConnection a d) ∧
    1/2+eta/4 ≤ mergingThreshold d ∧
    1/2 < mergingThreshold d ∧ mergingThreshold d < 1 := by
  let b : ℝ := 1/2+eta/2
  have hb0 : 1/2 < b := by dsimp [b]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hnear : |b-1/2| < eta := by rw [abs_of_pos (sub_pos.mpr hb0)]; dsimp [b]; linarith
  have h := single_superbalanced_front_strict_merging hd hb0 hb1 (hfront b hnear)
  have he : (b-1/2)/2=eta/4 := by dsimp [b]; ring
  simpa only [he] using h

end
end Pinning.Lattice
