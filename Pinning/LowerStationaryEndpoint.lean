import Pinning.LatticeConnectionRecovery
import Pinning.NondegenerateThresholds

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem incoming_threshold_ordered_stationary_connection {d : ℝ} (hd : 0 < d) :
    HasOrderedStationaryConnection (incomingThreshold d) d := by
  have ha0 := incoming_threshold_strictly_positive hd
  have hbound := (full_uniform_threshold_separation hd).2.1
  have hah : incomingThreshold d < 1/2 := by linarith
  let A : ℕ → ℝ := fun n => incomingThreshold d+(1/2-incomingThreshold d)*endpointProbe n
  have hconn : ∀ n, HasOrderedStationaryConnection (A n) d := by
    intro n
    have hp := endpoint_probe_bounds n
    have ht : incomingThreshold d < A n := by dsimp [A]; nlinarith
    have hh : A n < 1/2 := by dsimp [A]; nlinarith
    exact above_incoming_threshold_below_half_connection (ha0.trans ht) hh hd ht
  have hl : Filter.Tendsto A Filter.atTop (nhds (incomingThreshold d)) := by
    simpa only [A,mul_zero,add_zero] using
      (tendsto_const_nhds (x:=incomingThreshold d)).add
        (endpoint_probe_tendsto.const_mul (1/2-incomingThreshold d))
  rcases stationary_connections_compactness hl ⟨ha0,by linarith⟩ hd hconn with h | h
  · exact h
  · exact lattice_connection_recovery_below_half ha0 hah hd h

theorem right_transmission_region_exact {a d : ℝ}
    (ha : 0 < a) (_ha1 : a < 1) (hd : 0 < d) :
    RightTransmissionRegion a d ↔ a < incomingThreshold d := by
  refine ⟨fun hR => ?_,fun h => below_incoming_threshold_in_right_region ha hd h⟩
  have hb := right_region_threshold_bound hR
  apply lt_of_le_of_ne hb
  intro he
  obtain ⟨W,hW,_⟩ := incoming_threshold_ordered_stationary_connection hd
  exact stationary_connection_excludes_right_region hd hW (by simpa only [he] using hR)

end
end Pinning.Lattice
