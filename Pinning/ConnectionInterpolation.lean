import Pinning.TranslatedLineSeed
import Pinning.FailedConnectionCore

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem ordered_seed_below_connection {a d H : ℝ} {L U : Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 < d) (hH : 0 < H)
    (hr : ∀ x, 0 ≤ L x ∧ L x ≤ 1) (hc : InSpatialCone L)
    (hs : ∀ x, 0 ≤ residual a d L x) (hU : IsConnectionBarrier a d U)
    (ho : ∀ x, L x ≤ U x)
    (hI : Filter.Tendsto (fun n => L (.site .incoming n)) Filter.atTop (nhds H)) :
    HasOrderedStationaryConnection a d := by
  obtain ⟨u,hu⟩ := exists_global_junction_orbit ha hd.le hr
  obtain ⟨W,hWr,hWs,hWc,hLW,hl⟩ := spatial_subsolution_stationary_limit ha hd.le hu hc hs
  have hupper := solution_below_supersolution ha.1 ha.2 hd.le hu.2.1 hu.2.2.2
    hu.2.2.1 hU.2.1 hU.1 (by simpa only [hu.1] using ho)
  have hWU : ∀ x, W x ≤ U x := by
    intro x
    exact le_of_tendsto (hl x) (Filter.eventually_atTop.mpr ⟨0,fun t ht => hupper x t ht⟩)
  have hWO : Filter.Tendsto (fun n => W (.site .out₁ n)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU.2.2.2.1
      (fun n => (hWr _).1) (fun n => hWU _)
  have hnc : ∃ x y, W x ≠ W y := by
    by_contra hn
    push Not at hn
    have he : ∀ x, W x=W .junction := fun x => hn x .junction
    have hconst : Filter.Tendsto (fun _ : ℕ => W .junction) Filter.atTop (nhds 0) := by
      simpa only [he] using hWO
    have h0 : W .junction=0 := tendsto_nhds_unique tendsto_const_nhds hconst
    have hle : H ≤ 0 := le_of_tendsto hI (Filter.Eventually.of_forall (fun n => by
      have h := hLW (.site .incoming n)
      simpa only [he,h0] using h))
    exact (not_le_of_gt hH) hle
  obtain ⟨hWI,hO1,hO2⟩ := stationary_junction_spatial_cone_ends hd hWr hWs hWc hnc
  exact ⟨W,⟨hWs,fun x => (hWs x).le,hWr,hWI,hO1,hO2⟩,hWc⟩

/-- Full manuscript interpolation lemma: the smaller-parameter connection
    has no symmetry or spatial-order hypothesis. -/
theorem stationary_connection_interpolation {c a b d : ℝ} (hc0 : 0 < c)
    (hca : c < a) (hab : a < b) (hb1 : b < 1) (hd : 0 < d)
    (hUc : HasStationaryConnection c d) (hWb : HasOrderedStationaryConnection b d) :
    HasOrderedStationaryConnection a d := by
  obtain ⟨U,hU⟩ := hUc
  obtain ⟨W,hW,hcone⟩ := hWb
  have ha0 : 0 < a := hc0.trans hca
  have ha1 : a < 1 := hab.trans hb1
  let e := clippingAllowance a b
  obtain ⟨he,hgap,heA,heOne,hheight⟩ := clipping_allowance_properties ha0 hab ha1
  have he1 : e < 1 := by dsimp [e]; linarith
  let v := clippedLine (signedProfile W) e
  have hvr : ∀ k, 0 ≤ v k ∧ v k ≤ 1-e :=
    clipped_line_bounds (signed_profile_range hW.2.2.1) he1.le
  have hvm : Antitone v := clipped_line_antitone (spatial_cone_signed_order hcone)
  have hvs : ∀ k, 0 ≤ lineResidual a d v k := clipped_line_subsolution
    ha0 hab ha1 hd.le he.le le_rfl (signed_profile_range hW.2.2.1)
    (stationary_signed_line_subsolution hd.le hW.1 hcone)
  have hvz := clipped_signed_zero_right he (spatial_cone_signed_order hcone) hW.2.2.2.2.1
  have hvI := clipped_signed_incoming_limit he1.le hW.2.2.2.1
  obtain ⟨L,hLs,hLr,hLc,hLU,hLI⟩ := translated_line_seed hd.le
    (show 1-e < 1 by linarith) hvr hvm hvs hvz hvI
    (fun x => (hU.2.2.1 x).1) hU.2.2.2.1
  exact ordered_seed_below_connection (H:=1-e) ⟨ha0.le,ha1.le⟩ hd (by linarith)
    (fun x => ⟨(hLr x).1,(hLr x).2.trans (by linarith)⟩) hLc hLs
    (connection_barrier_larger_detuning hca.le hU.2) hLU hLI

end
end Pinning.Lattice
