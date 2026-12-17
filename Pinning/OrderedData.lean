import Pinning.InvasionThresholds

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def IsGlobalJunctionOrbit (a d : ℝ) (V : Vertex → ℝ) (u : ℝ → Vertex → ℝ) : Prop :=
  u 0=V ∧ (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
    (∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) ∧
    (∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t)

theorem ordered_data_high_invasion {a d : ℝ} {P V : Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (hV : ∀ x, 0 ≤ V x ∧ V x ≤ 1)
    (hp : ∃ p, IsGlobalJunctionOrbit a d P p ∧
      ∀ x, Filter.Tendsto (fun t => p t x) Filter.atTop (nhds 1))
    (hi : ∀ x, P x ≤ V x) :
    ∃ u, IsGlobalJunctionOrbit a d V u ∧
      ∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1) := by
  obtain ⟨p,hp,hl⟩ := hp
  obtain ⟨u,hu⟩ := exists_global_junction_orbit ha hd hV
  have ho := global_solution_comparison ha.1 ha.2 hd hp.2.1 hu.2.1 hp.2.2.2 hu.2.2.2
    hp.2.2.1 hu.2.2.1 (fun x => by rw [hp.1,hu.1]; exact hi x)
  refine ⟨u,hu,?_⟩
  intro x
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl x) tendsto_const_nhds
  · exact Filter.eventually_atTop.mpr ⟨0,fun t ht => ho x t ht⟩
  · exact Filter.eventually_atTop.mpr ⟨0,fun t ht => (hu.2.2.1 x t ht).2⟩

theorem ordered_data_low_invasion {a d : ℝ} {P V : Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (hV : ∀ x, 0 ≤ V x ∧ V x ≤ 1)
    (hp : ∃ p, IsGlobalJunctionOrbit a d P p ∧
      ∀ x, Filter.Tendsto (fun t => p t x) Filter.atTop (nhds 0))
    (hi : ∀ x, V x ≤ P x) :
    ∃ u, IsGlobalJunctionOrbit a d V u ∧
      ∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 0) := by
  obtain ⟨p,hp,hl⟩ := hp
  obtain ⟨u,hu⟩ := exists_global_junction_orbit ha hd hV
  have ho := global_solution_comparison ha.1 ha.2 hd hu.2.1 hp.2.1 hu.2.2.2 hp.2.2.2
    hu.2.2.1 hp.2.2.1 (fun x => by rw [hp.1,hu.1]; exact hi x)
  refine ⟨u,hu,?_⟩
  intro x
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hl x)
  · exact Filter.eventually_atTop.mpr ⟨0,fun t ht => (hu.2.2.1 x t ht).1⟩
  · exact Filter.eventually_atTop.mpr ⟨0,fun t ht => ho x t ht⟩

theorem incoming_invasion_ordered_data {a d : ℝ} {N : ℕ} {V : Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (hV : ∀ x, 0 ≤ V x ∧ V x ≤ 1)
    (hp : IncomingInvasion a d N) (hi : ∀ x, incomingStep N x ≤ V x) :
    ∃ u, IsGlobalJunctionOrbit a d V u ∧
      ∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1) := by
  obtain ⟨p,hiP,hc,hr,hODE,hl⟩ := hp
  exact ordered_data_high_invasion ha hd hV ⟨p,⟨hiP,hc,hr,hODE⟩,hl⟩ hi

theorem merging_invasion_ordered_data {a d : ℝ} {N1 N2 : ℕ} {V : Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (hV : ∀ x, 0 ≤ V x ∧ V x ≤ 1)
    (hp : LeftInvasion a d N1 N2) (hi : ∀ x, V x ≤ leftPreparation N1 N2 x) :
    ∃ u, IsGlobalJunctionOrbit a d V u ∧
      ∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 0) := by
  obtain ⟨p,hiP,hc,hr,hODE,hl⟩ := hp
  exact ordered_data_low_invasion ha hd hV ⟨p,⟨hiP,hc,hr,hODE⟩,hl⟩ hi

end
end Pinning.Lattice
