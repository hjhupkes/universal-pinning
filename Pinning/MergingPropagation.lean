import Pinning.MergingGraph

set_option autoImplicit false
open MeasureTheory
namespace Pinning.Lattice
noncomputable section

theorem merging_high_propagation {c alpha b d : ℝ} (hc : 0 < c) (hca : c < alpha)
    (halpha : alpha < b) (hbhalf : b < 1/2) (hD : mergingD alpha b ≤ d) (N1 N2 : ℕ) :
    ∃ e shift : ℝ, ∃ z : ℝ → Vertex → ℝ,
      0 < e ∧ c < 1-e ∧ z 0=mergingPreparation N1 N2 ∧
      (∀ x, ContinuousOn (fun t => z t x) (Set.Ici 0)) ∧
      (∀ x t, 0 ≤ t → 0 ≤ z t x ∧ z t x ≤ 1) ∧
      (∀ x t, 0 < t → HasDerivAt (fun s => z s x) (residual c d (z t) x) t) ∧
      (∀ x, Filter.Tendsto (fun t => z t x) Filter.atTop (nhds 1)) ∧
      (∀ x t, 0 ≤ t → mergingClipped b d (broadSpeed alpha b) shift e t x ≤ z t x) := by
  have hb₀ : 0 < b := hc.trans (hca.trans halpha)
  have hcone : c < 1 := by linarith
  have hdc := merging_D_constraints hD
  let e := clippingAllowance c alpha
  have he := clipping_allowance_properties hc hca hcone
  have heone : e ≤ 1 := by dsimp [e]; linarith [he.1,he.2.2.2.1]
  have hv : 0 < broadSpeed alpha b := by
    unfold broadSpeed
    exact div_pos (sub_pos.mpr halpha) (mul_pos (by norm_num) (broad_constants_pos hb₀ hbhalf).1)
  obtain ⟨shift,_,hi⟩ := merging_clipped_below_preparation (d:=d) (e:=e)
    hb₀ hbhalf hdc.1 he.1 heone (broadSpeed alpha b) N1 N2
  let V := mergingClipped b d (broadSpeed alpha b) shift e
  have hVr : ∀ x t, 0 ≤ t → 0 ≤ V t x ∧ V t x ≤ 1 := by
    intro x t _
    have h := broad_clipped_range hb₀ hbhalf he.1.le heone 1 d (broadSpeed alpha b) shift t (mergingVertex x)
    exact ⟨h.1,h.2.trans (by linarith [he.1])⟩
  have hVac : ∀ T, 0 ≤ T → ∀ x, AbsolutelyContinuousOnInterval (fun t => V t x) 0 T := by
    intro T _ x
    exact (broad_clipped_lipschitz hb₀ hbhalf hv.le 1 d shift e (mergingVertex x)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hVsub : ∀ x, ∀ᵐ t ∂volume, 0 ≤ t → deriv (fun s => V s x) t ≤ residual c d (V t) x := by
    intro x
    apply Filter.Eventually.of_forall
    intro t _
    apply lower_clipped_moving_subsolution (W:=mergingMoving b d (broadSpeed alpha b) shift)
      hc.le hdc.1.le he.1.le he.2.1 he.2.2.1 he.2.2.2.1
    · intro y s
      have h := broad_moving_range hb₀ hbhalf 1 d (broadSpeed alpha b) shift s (mergingVertex y)
      exact ⟨h.1.le,h.2.le⟩
    · intro y s
      exact (merging_moving_hasDerivAt hb₀ hbhalf d (broadSpeed alpha b) shift s y).differentiableAt
    · intro y s
      exact merging_moving_subsolution hb₀ hbhalf (hc.trans hca).le halpha hD shift y s
  have hVm : ∀ x, MonotoneOn (fun t => V t x) (Set.Ici 0) :=
    fun x => (broad_clipped_monotone hb₀ hbhalf hv.le 1 d shift e (mergingVertex x)).monotoneOn _
  have hVl : ∀ x, Filter.Tendsto (fun t => V t x) Filter.atTop (nhds (1-e)) :=
    fun x => broad_clipped_limit hb₀ hbhalf hv heone 1 d shift (mergingVertex x)
  obtain ⟨z,hzi,hzc,hzr,hzODE⟩ := exists_global_junction_orbit ⟨hc.le,hcone.le⟩ hdc.1.le
    (merging_preparation_range N1 N2)
  have hini : ∀ x, V 0 x ≤ z 0 x := by simpa only [hzi] using hi
  have hinv := ac_moving_plateau_invades hc hcone.le hdc.1.le he.2.2.2.2
    hVac hVsub hVr hVm hVl hzc hzODE hzr hini
  have hcmp := ac_subsolution_below_classical ⟨hc.le,hcone.le⟩ hdc.1.le hVac hVsub hVr hzc hzODE hzr hini
  exact ⟨e,shift,z,he.1,he.2.2.2.2,hzi,hzc,hzr,hzODE,hinv,hcmp⟩

theorem merging_zero_propagation {a alpha b d : ℝ} (ha : 0 < 1-a) (haa : 1-a < alpha)
    (halpha : alpha < b) (hbhalf : b < 1/2) (hD : mergingD alpha b ≤ d) (N1 N2 : ℕ) :
    ∃ e shift : ℝ, ∃ u : ℝ → Vertex → ℝ,
      0 < e ∧ e < a ∧ u 0=leftPreparation N1 N2 ∧
      (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
      (∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) ∧
      (∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 0)) ∧
      (∀ x t, 0 ≤ t → u t x ≤ 1-mergingClipped b d (broadSpeed alpha b) shift e t x) := by
  obtain ⟨e,shift,z,he,hce,hzi,hzc,hzr,hzODE,hzlim,hcmp⟩ :=
    merging_high_propagation ha haa halpha hbhalf hD N1 N2
  let u : ℝ → Vertex → ℝ := fun t x => 1-z t x
  refine ⟨e,shift,u,he,by linarith,?_,?_,?_,?_,?_,?_⟩
  · funext x
    simp [u,hzi,mergingPreparation]
  · intro x; exact continuousOn_const.sub (hzc x)
  · intro x t ht; dsimp [u]; constructor <;> linarith [(hzr x t ht).1,(hzr x t ht).2]
  · intro x t ht
    change HasDerivAt (fun s => 1-z s x) (residual a d (fun y => 1-z t y) x) t
    rw [residual_reflection]
    exact (hzODE x t ht).const_sub 1
  · intro x
    have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (hzlim x)
    simpa only [u,sub_self] using h
  · intro x t ht; dsimp [u]; linarith [hcmp x t ht]

theorem merging_low_plateau_speed {b d e level : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hd : 0 < d) (he : 0 ≤ e) (hl : 0 < level) (hlone : level < 1-e) (v shift : ℝ) :
    ∃ z : ℝ, broadProfile b z=level+e ∧ ∀ (n : ℕ) (t : ℝ),
      (1-mergingClipped b d v shift e t (.site .incoming n) ≤ 1-level ↔
        (n:ℝ)+1 ≤ (v*Real.sqrt d)*t-(shift+z)*Real.sqrt d) := by
  obtain ⟨z,hz,hpos⟩ := broad_clipped_outgoing_speed hb₀ hbhalf hd he hl hlone 1 v shift
  refine ⟨z,hz,?_⟩
  intro n t
  have hlevel : 1-mergingClipped b d v shift e t (.site .incoming n) ≤ 1-level ↔
      level ≤ mergingClipped b d v shift e t (.site .incoming n) := by constructor <;> intro h <;> linarith
  rw [hlevel]
  exact (hpos n t).1

def LeftInvasion (a d : ℝ) (N1 N2 : ℕ) : Prop :=
  ∃ u : ℝ → Vertex → ℝ, u 0=leftPreparation N1 N2 ∧
    (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
    (∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) ∧
    (∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) ∧
    (∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 0))

theorem merging_left_invasion {a alpha b d : ℝ} (ha : 0 < 1-a) (haa : 1-a < alpha)
    (halpha : alpha < b) (hbhalf : b < 1/2) (hD : mergingD alpha b ≤ d) (N1 N2 : ℕ) :
    LeftInvasion a d N1 N2 := by
  obtain ⟨e,shift,u,_,_,hui,huc,hur,huODE,hlim,_⟩ := merging_zero_propagation ha haa halpha hbhalf hD N1 N2
  exact ⟨u,hui,huc,hur,huODE,hlim⟩

theorem merging_uniform_above_half {A : ℝ} (hA : 1/2 < A) (hAone : A < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ d, D ≤ d → ∀ a ∈ Set.Ico A 1, ∀ N1 N2 : ℕ, LeftInvasion a d N1 N2 := by
  let alpha := (2*(1-A)+1/2)/3
  let b := ((1-A)+2*(1/2))/3
  have hα : 1-A < alpha := by dsimp [alpha]; linarith
  have hαb : alpha < b := by dsimp [alpha,b]; linarith
  have hbhalf : b < 1/2 := by dsimp [b]; linarith
  refine ⟨mergingD alpha b,?_,?_⟩
  · have h : (1:ℝ) ≤ mergingD alpha b := le_max_left _ _
    linarith
  · intro d hd a ha N1 N2
    exact merging_left_invasion (by linarith [ha.2]) (by linarith [ha.1]) hαb hbhalf hd N1 N2

end
end Pinning.Lattice
