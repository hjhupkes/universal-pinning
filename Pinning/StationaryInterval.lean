import Pinning.RightContinuation
import Pinning.LowerStationaryEndpoint
import Pinning.InteriorConnections
import Pinning.ClippedLayerInvasion
import Mathlib.Topology.Order.DenselyOrdered

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def stationaryParameters (d : ℝ) : Set ℝ :=
  {a | 0 < a ∧ a < 1 ∧ HasStationaryConnection a d}

theorem stationary_connection_strict_upper_threshold {a d : ℝ}
    (ha : 0 < a ∧ a < 1) (hd : 0 < d) (hc : HasStationaryConnection a d) :
    a < mergingThreshold d := by
  obtain ⟨W,hW⟩ := hc
  have hloc := stationary_connection_threshold_localization ha.1 ha.2 hd hW
  apply lt_of_le_of_ne hloc.2.2.2
  intro he
  obtain ⟨delta,hdelta,had,hext⟩ := stationary_connection_right_continuation ha hd ⟨W,hW⟩
  obtain ⟨V,hV,_⟩ := hext (a+delta/2) (by linarith) (by linarith)
  have hbad := (stationary_connection_threshold_localization
    (by linarith : 0 < a+delta/2) (by linarith : a+delta/2 < 1) hd hV).2.2.2
  linarith

theorem no_stationary_connection_at_merging_threshold {d : ℝ} (hd : 0 < d) :
    ¬ HasStationaryConnection (mergingThreshold d) d := by
  intro hc
  have hb := full_uniform_threshold_separation hd
  have h := stationary_connection_strict_upper_threshold
    ⟨by linarith [hb.2.2.1],hb.2.2.2.1⟩ hd hc
  exact (lt_irrefl _) h

theorem stationary_connection_iff_threshold_interval {a d : ℝ}
    (ha : 0 < a ∧ a < 1) (hd : 0 < d) :
    HasStationaryConnection a d ↔ incomingThreshold d ≤ a ∧ a < mergingThreshold d := by
  constructor
  · intro hc
    obtain ⟨W,hW⟩ := hc
    exact ⟨(stationary_connection_threshold_localization ha.1 ha.2 hd hW).2.2.1,
      stationary_connection_strict_upper_threshold ha hd ⟨W,hW⟩⟩
  · rintro ⟨hr,hl⟩
    rcases eq_or_lt_of_le hr with he | hr
    · obtain ⟨W,hW,_⟩ := incoming_threshold_ordered_stationary_connection hd
      exact he ▸ ⟨W,hW⟩
    · obtain ⟨W,hW,_⟩ := strict_threshold_gap_ordered_connections hd hr hl
      exact ⟨W,hW⟩

theorem ordered_stationary_connection_iff_threshold_interval {a d : ℝ}
    (ha : 0 < a ∧ a < 1) (hd : 0 < d) :
    HasOrderedStationaryConnection a d ↔ incomingThreshold d ≤ a ∧ a < mergingThreshold d := by
  constructor
  · rintro ⟨W,hW,_⟩
    exact (stationary_connection_iff_threshold_interval ha hd).mp ⟨W,hW⟩
  · rintro ⟨hr,hl⟩
    rcases eq_or_lt_of_le hr with he | hr
    · exact he ▸ incoming_threshold_ordered_stationary_connection hd
    · exact strict_threshold_gap_ordered_connections hd hr hl

theorem stationary_parameter_set_exact {d : ℝ} (hd : 0 < d) :
    stationaryParameters d=Set.Ico (incomingThreshold d) (mergingThreshold d) := by
  ext a
  constructor
  · rintro ⟨ha,ha1,hc⟩
    exact (stationary_connection_iff_threshold_interval ⟨ha,ha1⟩ hd).mp hc
  · rintro ⟨hr,hl⟩
    have ha := (incoming_threshold_strictly_positive hd).trans_le hr
    have ha1 := hl.trans (merging_threshold_strictly_below_one hd)
    exact ⟨ha,ha1,(stationary_connection_iff_threshold_interval ⟨ha,ha1⟩ hd).mpr ⟨hr,hl⟩⟩

/-- Entire stationary-interval corollary, including the real closure and
    both extremal identities. Strict pinning at balance is not an input. -/
theorem stationary_parameter_endpoints_and_closure {d : ℝ} (hd : 0 < d) :
    stationaryParameters d=Set.Ico (incomingThreshold d) (mergingThreshold d) ∧
    sInf (stationaryParameters d)=incomingThreshold d ∧
    sSup (stationaryParameters d)=mergingThreshold d ∧
    closure (stationaryParameters d)=Set.Icc (incomingThreshold d) (mergingThreshold d) := by
  have hb := full_uniform_threshold_separation hd
  have hgap : incomingThreshold d < mergingThreshold d := by linarith [hb.2.2.2.2]
  rw [stationary_parameter_set_exact hd]
  exact ⟨rfl,csInf_Ico hgap,csSup_Ico hgap,closure_Ico hgap.ne⟩

/-- The leftward region is explicit above balance without importing strict
    separation of the merging threshold from balance. -/
theorem left_transmission_region_exact_above_half {a d : ℝ}
    (hh : 1/2 < a) (ha1 : a < 1) (hd : 0 < d) :
    LeftTransmissionRegion a d ↔ mergingThreshold d ≤ a := by
  refine ⟨left_region_threshold_bound,fun h => ?_⟩
  apply no_connection_above_half_left_transmission hh ha1 hd
  intro hc
  have hlt := stationary_connection_strict_upper_threshold ⟨by linarith,ha1⟩ hd hc
  exact (not_lt_of_ge h) hlt

/-- The full leftward identity has one explicit remaining analytic premise. -/
theorem left_transmission_region_exact_of_strict_balance {a d : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hd : 0 < d)
    (hbalance : 1/2 < mergingThreshold d) :
    LeftTransmissionRegion a d ↔ mergingThreshold d ≤ a := by
  refine ⟨left_region_threshold_bound,fun h => ?_⟩
  exact (left_transmission_region_exact_above_half (hbalance.trans_le h) ha1 hd).mpr h

end
end Pinning.Lattice
