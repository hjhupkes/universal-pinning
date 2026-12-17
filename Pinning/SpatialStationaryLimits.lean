import Pinning.StationarySpatialOrder
import Pinning.Dynamics

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem global_orbit_state_reflection {a d : ℝ} {P : Vertex → ℝ}
    {u : ℝ → Vertex → ℝ} (hu : IsGlobalJunctionOrbit a d P u) :
    IsGlobalJunctionOrbit (1-a) d (fun x => 1-P x) (fun t x => 1-u t x) := by
  refine ⟨?_,?_,?_,?_⟩
  · funext x; change 1-u 0 x=1-P x; rw [hu.1]
  · intro x; exact continuousOn_const.sub (hu.2.1 x)
  · intro x t ht; constructor <;> linarith [(hu.2.2.1 x t ht).1,(hu.2.2.1 x t ht).2]
  · intro x t ht
    convert (hu.2.2.2 x t ht).const_sub 1 using 1
    rw [residual_reflection]
    simp only [sub_sub_cancel]

theorem spatial_cone_of_pointwise_limit {u : ℝ → Vertex → ℝ} {W : Vertex → ℝ}
    (hc : ∀ t, 0 ≤ t → InSpatialCone (u t))
    (hl : ∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds (W x))) :
    InSpatialCone W := by
  constructor
  · intro n
    have he : Filter.Tendsto (fun t => u t (.site .out₁ n)) Filter.atTop
        (nhds (W (.site .out₂ n))) := by
      apply (hl (.site .out₂ n)).congr'
      exact Filter.eventually_atTop.mpr ⟨0,fun t ht => (hc t ht).1 n |>.symm⟩
    exact tendsto_nhds_unique (hl _) he
  · intro x
    exact le_of_tendsto ((hl (edgeLow x)).sub (hl (edgeHigh x)))
      (Filter.eventually_atTop.mpr ⟨0,fun t ht => (hc t ht).2 x⟩)

theorem spatial_subsolution_stationary_limit {a d : ℝ} {P : Vertex → ℝ}
    {u : ℝ → Vertex → ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d)
    (hu : IsGlobalJunctionOrbit a d P u) (hc : InSpatialCone P)
    (hs : ∀ x, 0 ≤ residual a d P x) :
    ∃ W : Vertex → ℝ, (∀ x, 0 ≤ W x ∧ W x ≤ 1) ∧
      (∀ x, residual a d W x=0) ∧ InSpatialCone W ∧
      (∀ x, P x ≤ W x) ∧
      (∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds (W x))) := by
  obtain ⟨W,hr,hstat,hl⟩ := stationary_limit_from_subsolution ha.1 ha.2 hd
    hu.2.1 hu.2.2.2 hu.2.2.1 (by simpa only [hu.1] using hs)
  have hlo := solution_above_subsolution ha.1 ha.2 hd hu.2.1 hu.2.2.2 hu.2.2.1
    (fun x => by simpa only [hu.1] using hu.2.2.1 x 0 le_rfl) hs
    (fun x => by rw [hu.1])
  refine ⟨W,hr,hstat,spatial_cone_of_pointwise_limit
    (junction_spatial_cone_preserved ha hd hu hc) hl,?_,hl⟩
  intro x
  exact ge_of_tendsto (hl x) (Filter.eventually_atTop.mpr ⟨0,fun t ht => hlo x t ht⟩)

theorem spatial_supersolution_stationary_limit {a d : ℝ} {P : Vertex → ℝ}
    {u : ℝ → Vertex → ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d)
    (hu : IsGlobalJunctionOrbit a d P u) (hc : InSpatialCone P)
    (hs : IsSupersolution a d P) :
    ∃ W : Vertex → ℝ, (∀ x, 0 ≤ W x ∧ W x ≤ 1) ∧
      (∀ x, residual a d W x=0) ∧ InSpatialCone W ∧
      (∀ x, W x ≤ P x) ∧
      (∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds (W x))) := by
  have hv := global_orbit_state_reflection hu
  have har : 0 ≤ 1-a ∧ 1-a ≤ 1 := by constructor <;> linarith [ha.1,ha.2]
  have hsub : ∀ x, 0 ≤ residual (1-a) d (fun y => 1-P y) x := by
    intro x; rw [residual_reflection,sub_sub_cancel]; exact neg_nonneg.mpr (hs x)
  obtain ⟨R,hr,hstat,hl⟩ := stationary_limit_from_subsolution har.1 har.2 hd
    hv.2.1 hv.2.2.2 hv.2.2.1 (by simpa only [hv.1] using hsub)
  let W : Vertex → ℝ := fun x => 1-R x
  have hlim : ∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds (W x)) := by
    intro x
    simpa [W] using (tendsto_const_nhds (x:=(1:ℝ))).sub (hl x)
  have hbound := solution_below_supersolution ha.1 ha.2 hd hu.2.1 hu.2.2.2 hu.2.2.1
    (fun x => by simpa only [hu.1] using hu.2.2.1 x 0 le_rfl) hs (fun x => by rw [hu.1])
  refine ⟨W,?_,?_,spatial_cone_of_pointwise_limit
    (junction_spatial_cone_preserved ha hd hu hc) hlim,?_,hlim⟩
  · intro x; dsimp [W]; constructor <;> linarith [(hr x).1,(hr x).2]
  · intro x
    have he := residual_reflection a d R x
    rw [hstat x,neg_zero] at he
    exact he
  · intro x
    exact le_of_tendsto (hlim x) (Filter.eventually_atTop.mpr ⟨0,fun t ht => hbound x t ht⟩)

end
end Pinning.Lattice
