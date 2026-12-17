import Pinning.FailedConnectionCore

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem stationary_cone_constant_of_no_connection {a d : ℝ} {W : Vertex → ℝ}
    (hd : 0 < d) (hr : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (hs : ∀ x, residual a d W x=0) (hc : InSpatialCone W)
    (hn : ¬ HasStationaryConnection a d) : ∀ x, W x=W .junction := by
  intro x
  by_contra hx
  obtain ⟨hi,ho1,ho2⟩ := stationary_junction_spatial_cone_ends hd hr hs hc ⟨x,.junction,hx⟩
  exact hn ⟨W,hs,fun y => (hs y).le,hr,hi,ho1,ho2⟩

theorem stationary_constant_reaction_root {a d : ℝ} {W : Vertex → ℝ}
    (hs : residual a d W .junction=0) (hc : ∀ x, W x=W .junction) :
    W .junction=0 ∨ W .junction=1 ∨ W .junction=a := by
  have hf : f a (W .junction)=0 := by
    simp only [residual,hub,hc] at hs
    nlinarith
  simp only [f,mul_eq_zero,sub_eq_zero] at hf
  rcases hf with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr h)

theorem high_seed_invades_of_no_connection {a d H : ℝ} {L : Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 < d) (hH : a < H)
    (hr : ∀ x, 0 ≤ L x ∧ L x ≤ 1) (hc : InSpatialCone L)
    (hs : ∀ x, 0 ≤ residual a d L x)
    (hi : Filter.Tendsto (fun n => L (.site .incoming n)) Filter.atTop (nhds H))
    (hn : ¬ HasStationaryConnection a d) : HighOrbit a d L := by
  obtain ⟨u,hu⟩ := exists_global_junction_orbit ha hd.le hr
  obtain ⟨W,hWr,hWs,hWc,hLW,hl⟩ := spatial_subsolution_stationary_limit ha hd.le hu hc hs
  have he := stationary_cone_constant_of_no_connection hd hWr hWs hWc hn
  have hHW : H ≤ W .junction := le_of_tendsto hi (Filter.Eventually.of_forall (fun n => by
    simpa only [he] using hLW (.site .incoming n)))
  have h1 : W .junction=1 := by
    rcases stationary_constant_reaction_root (hWs .junction) he with h | h | h
    · exact False.elim (by linarith [ha.1])
    · exact h
    · exact False.elim (by linarith)
  exact ⟨u,hu,fun x => by simpa only [he,h1] using hl x⟩

theorem low_seed_invades_of_no_connection {a d E : ℝ} {S : Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 < d) (hE : E < a)
    (hr : ∀ x, 0 ≤ S x ∧ S x ≤ 1) (hc : InSpatialCone S)
    (hs : IsSupersolution a d S)
    (ho : Filter.Tendsto (fun n => S (.site .out₁ n)) Filter.atTop (nhds E))
    (hn : ¬ HasStationaryConnection a d) : LowOrbit a d S := by
  obtain ⟨u,hu⟩ := exists_global_junction_orbit ha hd.le hr
  obtain ⟨W,hWr,hWs,hWc,hWS,hl⟩ := spatial_supersolution_stationary_limit ha hd.le hu hc hs
  have he := stationary_cone_constant_of_no_connection hd hWr hWs hWc hn
  have hWE : W .junction ≤ E := ge_of_tendsto ho (Filter.Eventually.of_forall (fun n => by
    simpa only [he] using hWS (.site .out₁ n)))
  have h0 : W .junction=0 := by
    rcases stationary_constant_reaction_root (hWs .junction) he with h | h | h
    · exact h
    · exact False.elim (by linarith [ha.2])
    · exact False.elim (by linarith)
  exact ⟨u,hu,fun x => by simpa only [he,h0] using hl x⟩

end
end Pinning.Lattice
