import Pinning.ConnectionInterpolation
import Pinning.FailedPreparationConnections

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem balanced_interior_connection {d : ℝ} (hd : 0 < d)
    (hr : incomingThreshold d < 1/2) (hl : 1/2 < mergingThreshold d) :
    HasOrderedStationaryConnection (1/2) d := by
  let c := (incomingThreshold d+1/2)/2
  let b := (1/2+mergingThreshold d)/2
  have htc : incomingThreshold d < c := by dsimp [c]; linarith
  have hc : 0 < c := (incomingThreshold_nonneg d).trans_lt htc
  have hch : c < 1/2 := by dsimp [c]; linarith
  have hhb : 1/2 < b := by dsimp [b]; linarith
  have hbl : b < mergingThreshold d := by dsimp [b]; linarith
  have hb : b < 1 := hbl.trans_le (mergingThreshold_le_one d)
  obtain ⟨U,hU,_⟩ := above_incoming_threshold_below_half_connection hc hch hd htc
  exact stationary_connection_interpolation hc hch hhb hb hd ⟨U,hU⟩
    (below_merging_threshold_above_half_connection hhb hb hd hbl)

theorem strict_threshold_gap_ordered_connections {a d : ℝ} (hd : 0 < d)
    (hr : incomingThreshold d < a) (hl : a < mergingThreshold d) :
    HasOrderedStationaryConnection a d := by
  rcases lt_trichotomy a (1/2:ℝ) with hh | hh | hh
  · exact above_incoming_threshold_below_half_connection
      ((incomingThreshold_nonneg d).trans_lt hr) hh hd hr
  · subst a
    exact balanced_interior_connection hd hr hl
  · exact below_merging_threshold_above_half_connection hh
      (hl.trans_le (mergingThreshold_le_one d)) hd hl

end
end Pinning.Lattice
