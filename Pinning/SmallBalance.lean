import Pinning.StationaryInterval

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- The unresolved strict balance claim is precisely balanced junction
    existence, using only the already checked stationary classification. -/
theorem balanced_connection_iff_strict_merging_threshold {d : ℝ} (hd : 0 < d) :
    HasStationaryConnection (1/2) d ↔ 1/2 < mergingThreshold d := by
  have h := stationary_connection_iff_threshold_interval (a:=1/2) (by norm_num) hd
  have hb := (full_uniform_threshold_separation hd).2.1
  exact ⟨fun hc => (h.mp hc).2,fun hg => h.mpr ⟨by linarith,hg⟩⟩

theorem balanced_ordered_connection_iff_strict_merging_threshold {d : ℝ} (hd : 0 < d) :
    HasOrderedStationaryConnection (1/2) d ↔ 1/2 < mergingThreshold d := by
  have h := ordered_stationary_connection_iff_threshold_interval (a:=1/2) (by norm_num) hd
  have hb := (full_uniform_threshold_separation hd).2.1
  exact ⟨fun hc => (h.mp hc).2,fun hg => h.mpr ⟨by linarith,hg⟩⟩

/-- Symmetry at balance can also be recovered without importing the full
    stationary interval: continue right, then interpolate with an earlier
    sub-balance connection. -/
theorem balanced_connection_has_ordered_connection {d : ℝ} (hd : 0 < d)
    (hc : HasStationaryConnection (1/2) d) : HasOrderedStationaryConnection (1/2) d := by
  obtain ⟨radius,hradius,hr1,hconn⟩ := stationary_connection_right_continuation (by norm_num) hd hc
  let b : ℝ := 1/2+radius/2
  have hhb : 1/2 < b := by dsimp [b]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hb := hconn b hhb (by dsimp [b]; linarith)
  let c : ℝ := (incomingThreshold d+1/2)/2
  have hbound := full_uniform_threshold_separation hd
  have hc0 : 0 < c := by dsimp [c]; linarith [hbound.1]
  have hch : c < 1/2 := by dsimp [c]; linarith [hbound.2.1]
  have htc : incomingThreshold d < c := by dsimp [c]; linarith [hbound.2.1]
  obtain ⟨U,hU,_⟩ := above_incoming_threshold_below_half_connection hc0 hch hd htc
  exact stationary_connection_interpolation hc0 hch hhb hb1 hd ⟨U,hU⟩ hb

/-- A genuine balanced connection gives a closed positive pinning interval
    by the already checked continuation theorem. -/
theorem balanced_connection_positive_interval {d : ℝ} (hd : 0 < d)
    (hc : HasStationaryConnection (1/2) d) :
    ∃ delta : ℝ, 0 < delta ∧ 1/2+delta < 1 ∧
      (∀ a : ℝ, 1/2 ≤ a → a ≤ 1/2+delta → HasOrderedStationaryConnection a d) ∧
      1/2+delta ≤ mergingThreshold d ∧ 1/2 < mergingThreshold d := by
  obtain ⟨radius,hradius,hr1,hconn⟩ := stationary_connection_right_continuation (by norm_num) hd hc
  let delta := radius/2
  have hconn' : ∀ a : ℝ, 1/2 ≤ a → a ≤ 1/2+delta →
      HasOrderedStationaryConnection a d := by
    intro a ha ha'
    rcases eq_or_lt_of_le ha with he | ha
    · exact he ▸ balanced_connection_has_ordered_connection hd hc
    · apply hconn a ha
      dsimp [delta] at ha'
      linarith
  obtain ⟨W,hW,_⟩ := hconn' (1/2+delta) (by dsimp [delta]; linarith) le_rfl
  have ha0 : 0 < 1/2+delta := by dsimp [delta]; linarith
  have ha1 : 1/2+delta < 1 := by dsimp [delta]; linarith
  have hbound := (stationary_connection_threshold_localization ha0 ha1 hd hW).2.2.2
  exact ⟨delta,by dsimp [delta]; linarith,ha1,hconn',hbound,by dsimp [delta] at hbound; linarith⟩

/-- Both explicit small-diffusion barriers are valid at balance including
    d=1/16. No ordinary-lattice pinning theorem is imported. -/
theorem small_diffusion_balanced_connection {d : ℝ}
    (hd : 0 < d) (hsmall : d ≤ 1/16) : HasStationaryConnection (1/2) d := by
  obtain ⟨W,hWs,hW⟩ := small_diffusion_stationary_connection (a:=1/2)
    (by norm_num) (by norm_num) hd (by norm_num at *; exact hsmall)
    (by norm_num at *; exact hsmall)
  exact ⟨W,hWs,hW⟩

theorem small_diffusion_strict_merging_balance {d : ℝ}
    (hd : 0 < d) (hsmall : d ≤ 1/16) : 1/2 < mergingThreshold d :=
  (balanced_connection_positive_interval hd
    (small_diffusion_balanced_connection hd hsmall)).choose_spec.2.2.2.2

/-- Entire merging-balance conclusion in the closed small-diffusion range. -/
theorem small_diffusion_balanced_pinning_interval {d : ℝ}
    (hd : 0 < d) (hsmall : d ≤ 1/16) :
    ∃ delta : ℝ, 0 < delta ∧ 1/2+delta < 1 ∧
      (∀ a : ℝ, 1/2 ≤ a → a ≤ 1/2+delta → HasOrderedStationaryConnection a d) ∧
      1/2+delta ≤ mergingThreshold d ∧ 1/2 < mergingThreshold d :=
  balanced_connection_positive_interval hd (small_diffusion_balanced_connection hd hsmall)

theorem small_diffusion_full_threshold_separation {d : ℝ}
    (hd : 0 < d) (hsmall : d ≤ 1/16) :
    0 < incomingThreshold d ∧ incomingThreshold d ≤ 2/5 ∧
      1/2 < mergingThreshold d ∧ mergingThreshold d < 1 ∧
      1/10 ≤ mergingThreshold d-incomingThreshold d := by
  obtain ⟨hr0,hr,_,hl1,hgap⟩ := full_uniform_threshold_separation hd
  exact ⟨hr0,hr,small_diffusion_strict_merging_balance hd hsmall,hl1,hgap⟩

/-- Both full-plane robust identities, including the merging endpoint,
    are unconditional in this stated small-diffusion regime. -/
theorem small_diffusion_exact_robust_regions {a d : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hd : 0 < d) (hsmall : d ≤ 1/16) :
    (RightTransmissionRegion a d ↔ a < incomingThreshold d) ∧
      (LeftTransmissionRegion a d ↔ mergingThreshold d ≤ a) := by
  exact ⟨right_transmission_region_exact ha ha1 hd,
    left_transmission_region_exact_of_strict_balance ha ha1 hd
      (small_diffusion_strict_merging_balance hd hsmall)⟩

end
end Pinning.Lattice
