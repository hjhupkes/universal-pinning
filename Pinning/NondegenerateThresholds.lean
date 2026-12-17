import Pinning.ConnectionCompactness
import Pinning.FailedPreparationConnections
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem no_ordered_lattice_endpoint_connections {d : ℝ} (hd : 0 < d) :
    ¬ HasOrderedLatticeConnection 0 d ∧ ¬ HasOrderedLatticeConnection 1 d := by
  have hnonconstant {W : ℤ → ℝ} (hI : Filter.Tendsto (fun n : ℕ => W (-(n:ℤ))) Filter.atTop (nhds 1))
      (hO : Filter.Tendsto (fun n : ℕ => W (n:ℤ)) Filter.atTop (nhds 0)) :
      ¬ ((∀ k, W k=0) ∨ (∀ k, W k=1)) := by
    rintro (h | h)
    · have he : Filter.Tendsto (fun _ : ℕ => (0:ℝ)) Filter.atTop (nhds 1) := by simpa only [h] using hI
      have hh : (0:ℝ)=1 := tendsto_nhds_unique tendsto_const_nhds he
      norm_num at hh
    · have he : Filter.Tendsto (fun _ : ℕ => (1:ℝ)) Filter.atTop (nhds 0) := by simpa only [h] using hO
      have hh : (1:ℝ)=0 := tendsto_nhds_unique tendsto_const_nhds he
      norm_num at hh
  constructor
  · rintro ⟨W,hr,hs,_,hI,hO⟩
    exact hnonconstant hI hO (stationary_line_zero_detuning_constant hd hr hs)
  · rintro ⟨W,hr,hs,_,hI,hO⟩
    exact hnonconstant hI hO (stationary_line_one_detuning_constant hd hr hs)

def endpointProbe (n : ℕ) : ℝ := 1/((n:ℝ)+3)

theorem endpoint_probe_bounds (n : ℕ) : 0 < endpointProbe n ∧ endpointProbe n < 1/2 := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hden : 0 < (n:ℝ)+3 := by linarith
  constructor
  · exact one_div_pos.mpr hden
  · apply (div_lt_iff₀ hden).mpr
    linarith

theorem endpoint_probe_tendsto : Filter.Tendsto endpointProbe Filter.atTop (nhds 0) := by
  change Filter.Tendsto (fun n : ℕ => 1/((n:ℝ)+3)) Filter.atTop (nhds 0)
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (Filter.tendsto_add_atTop_nat 3)
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_ofNat] using h

theorem incoming_threshold_strictly_positive {d : ℝ} (hd : 0 < d) : 0 < incomingThreshold d := by
  by_contra hn
  have hz : incomingThreshold d=0 := le_antisymm (le_of_not_gt hn) (incomingThreshold_nonneg d)
  have hc : ∀ n, HasOrderedStationaryConnection (endpointProbe n) d := by
    intro n
    exact above_incoming_threshold_below_half_connection (endpoint_probe_bounds n).1
      (endpoint_probe_bounds n).2 hd (by rw [hz]; exact (endpoint_probe_bounds n).1)
  rcases stationary_connections_compactness_at_height (theta:=(1/2:ℝ)) endpoint_probe_tendsto hd
      (by norm_num) (by norm_num) (by norm_num [f]) hc with hJ | hL
  · obtain ⟨W,hW,_⟩ := hJ
    exact (no_stationary_endpoint_connections hd).1 ⟨W,hW⟩
  · exact (no_ordered_lattice_endpoint_connections hd).1 hL

theorem merging_threshold_strictly_below_one {d : ℝ} (hd : 0 < d) : mergingThreshold d < 1 := by
  by_contra hn
  have hz : mergingThreshold d=1 := le_antisymm (mergingThreshold_le_one d) (le_of_not_gt hn)
  have hc : ∀ n, HasOrderedStationaryConnection (1-endpointProbe n) d := by
    intro n
    exact below_merging_threshold_above_half_connection (by linarith [(endpoint_probe_bounds n).2])
      (by linarith [(endpoint_probe_bounds n).1]) hd (by rw [hz]; linarith [(endpoint_probe_bounds n).1])
  have hl : Filter.Tendsto (fun n => 1-endpointProbe n) Filter.atTop (nhds (1:ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub endpoint_probe_tendsto
  rcases stationary_connections_compactness_at_height (theta:=(1/2:ℝ)) hl hd
      (by norm_num) (by norm_num) (by norm_num [f]) hc with hJ | hL
  · obtain ⟨W,hW,_⟩ := hJ
    exact (no_stationary_endpoint_connections hd).2 ⟨W,hW⟩
  · exact (no_ordered_lattice_endpoint_connections hd).2 hL

theorem nondegenerate_thresholds {d : ℝ} (hd : 0 < d) :
    0 < incomingThreshold d ∧ mergingThreshold d < 1 :=
  ⟨incoming_threshold_strictly_positive hd,merging_threshold_strictly_below_one hd⟩

theorem full_uniform_threshold_separation {d : ℝ} (hd : 0 < d) :
    0 < incomingThreshold d ∧ incomingThreshold d ≤ 2/5 ∧
      1/2 ≤ mergingThreshold d ∧ mergingThreshold d < 1 ∧
      (1/10:ℝ) ≤ mergingThreshold d-incomingThreshold d := by
  obtain ⟨astar,⟨hastar,hroot⟩,_⟩ := critical_root_exists_unique
  obtain ⟨hr,hl,hw⟩ := actual_uniform_threshold_bounds hastar hroot hd
  exact ⟨incoming_threshold_strictly_positive hd,hr,hl,merging_threshold_strictly_below_one hd,hw⟩

end
end Pinning.Lattice
