import Pinning.SpatialStationaryLimits

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def HasOrderedStationaryConnection (a d : ℝ) : Prop :=
  ∃ W : Vertex → ℝ, IsStationaryConnection a d W ∧ InSpatialCone W

theorem failed_high_preparation_connection {a d : ℝ} {L P : Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 < d)
    (hr : ∀ x, 0 ≤ L x ∧ L x ≤ 1) (hc : InSpatialCone L)
    (hs : ∀ x, 0 ≤ residual a d L x)
    (hI : Filter.Tendsto (fun n => L (.site .incoming n)) Filter.atTop (nhds 1))
    (hP : ∀ x, 0 ≤ P x ∧ P x ≤ 1) (ho : ∀ x, L x ≤ P x)
    (hfail : ¬ HighOrbit a d P) : HasOrderedStationaryConnection a d := by
  obtain ⟨u,hu⟩ := exists_global_junction_orbit ha hd.le hr
  obtain ⟨W,hWr,hWs,hWc,hLW,hl⟩ := spatial_subsolution_stationary_limit ha hd.le hu hc hs
  have hWI : Filter.Tendsto (fun n => W (.site .incoming n)) Filter.atTop (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hI tendsto_const_nhds
      (fun n => hLW _) (fun n => (hWr _).2)
  have hnc : ∃ x y, W x ≠ W y := by
    by_contra hn
    push Not at hn
    have he : ∀ x, W x=W .junction := fun x => hn x .junction
    have hconst : Filter.Tendsto (fun _ : ℕ => W .junction) Filter.atTop (nhds 1) := by
      simpa only [he] using hWI
    have h1 : W .junction=1 := tendsto_nhds_unique tendsto_const_nhds hconst
    have hinv : HighOrbit a d L := ⟨u,hu,fun x => by simpa only [he,h1] using hl x⟩
    exact hfail (ordered_data_high_invasion ha hd.le hP hinv ho)
  obtain ⟨_,hO1,hO2⟩ := stationary_junction_spatial_cone_ends hd hWr hWs hWc hnc
  exact ⟨W,⟨hWs,fun x => (hWs x).le,hWr,hWI,hO1,hO2⟩,hWc⟩

theorem failed_low_preparation_connection {a d : ℝ} {P S : Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 < d)
    (hr : ∀ x, 0 ≤ S x ∧ S x ≤ 1) (hc : InSpatialCone S)
    (hs : IsSupersolution a d S)
    (hO : Filter.Tendsto (fun n => S (.site .out₁ n)) Filter.atTop (nhds 0))
    (hP : ∀ x, 0 ≤ P x ∧ P x ≤ 1) (ho : ∀ x, P x ≤ S x)
    (hfail : ¬ LowOrbit a d P) : HasOrderedStationaryConnection a d := by
  obtain ⟨u,hu⟩ := exists_global_junction_orbit ha hd.le hr
  obtain ⟨W,hWr,hWs,hWc,hWS,hl⟩ := spatial_supersolution_stationary_limit ha hd.le hu hc hs
  have hWO : Filter.Tendsto (fun n => W (.site .out₁ n)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hO
      (fun n => (hWr _).1) (fun n => hWS _)
  have hnc : ∃ x y, W x ≠ W y := by
    by_contra hn
    push Not at hn
    have he : ∀ x, W x=W .junction := fun x => hn x .junction
    have hconst : Filter.Tendsto (fun _ : ℕ => W .junction) Filter.atTop (nhds 0) := by
      simpa only [he] using hWO
    have h0 : W .junction=0 := tendsto_nhds_unique tendsto_const_nhds hconst
    have hinv : LowOrbit a d S := ⟨u,hu,fun x => by simpa only [he,h0] using hl x⟩
    exact hfail (ordered_data_low_invasion ha hd.le hP hinv ho)
  obtain ⟨hI,hO1,hO2⟩ := stationary_junction_spatial_cone_ends hd hWr hWs hWc hnc
  exact ⟨W,⟨hWs,fun x => (hWs x).le,hWr,hI,hO1,hO2⟩,hWc⟩

end
end Pinning.Lattice
