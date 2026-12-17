import Pinning.BroadMotion

set_option autoImplicit false
open MeasureTheory
namespace Pinning.Lattice
noncomputable section

theorem broad_profile_mem_range {b u : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hu₀ : 0 < u) (hu₁ : u < 1) : ∃ z, broadProfile b z=u := by
  have hlim := broad_profile_limits hb₀ hbhalf
  obtain ⟨x,hx⟩ := ((tendsto_order.mp hlim.1).2 u hu₀).exists
  obtain ⟨y,hy⟩ := ((tendsto_order.mp hlim.2).1 u hu₁).exists
  exact mem_range_of_exists_le_of_exists_ge (broad_profile_C2 hb₀ hbhalf).continuous
    ⟨x,hx.le⟩ ⟨y,hy.le⟩

theorem positive_level_lower_clip {u e level : ℝ} (hl : 0 < level) :
    level ≤ max 0 (u-e) ↔ level+e ≤ u := by
  constructor
  · intro h
    by_cases hz : u-e ≤ 0
    · rw [max_eq_left hz] at h; linarith
    · rw [max_eq_right (le_of_not_ge hz)] at h; linarith
  · intro h
    exact (show level ≤ u-e by linarith).trans (le_max_right _ _)

theorem broad_clipped_outgoing_speed {b d e level : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hd : 0 < d) (he : 0 ≤ e) (hl : 0 < level) (hlone : level < 1-e)
    (r v shift : ℝ) :
    ∃ z : ℝ, broadProfile b z=level+e ∧ ∀ (n : ℕ) (t : ℝ),
      (level ≤ broadClipped b r d v shift e t (.site .out₁ n) ↔
        (n:ℝ)+1 ≤ (v*Real.sqrt d)*t-(shift+z)*Real.sqrt d) ∧
      (level ≤ broadClipped b r d v shift e t (.site .out₂ n) ↔
        (n:ℝ)+1 ≤ (v*Real.sqrt d)*t-(shift+z)*Real.sqrt d) := by
  obtain ⟨z,hz⟩ := broad_profile_mem_range hb₀ hbhalf (show 0 < level+e by linarith) (by linarith)
  have hroot := Real.sqrt_pos.mpr hd
  have hlevel (n : ℕ) (t : ℝ) :
      level ≤ max 0 (broadProfile b (v*t-shift-((n:ℝ)+1)/Real.sqrt d)-e) ↔
        (n:ℝ)+1 ≤ (v*Real.sqrt d)*t-(shift+z)*Real.sqrt d := by
    rw [positive_level_lower_clip hl,← hz,(broad_profile_strictMono hb₀ hbhalf).le_iff_le]
    constructor
    · intro h
      have hq : ((n:ℝ)+1)/Real.sqrt d ≤ v*t-shift-z := by linarith
      have hmul := (div_le_iff₀ hroot).mp hq
      nlinarith
    · intro h
      have hmul : (n:ℝ)+1 ≤ (v*t-shift-z)*Real.sqrt d := by nlinarith
      have hq := (div_le_iff₀ hroot).mpr hmul
      linarith
  refine ⟨z,hz,fun n t => ⟨?_,?_⟩⟩ <;>
    simpa only [broadClipped,lowerClip,broadMoving,broadOffset,sub_eq_add_neg] using hlevel n t

theorem broad_profile_propagation {a alpha b r d : ℝ} (ha : 0 < a) (haa : a < alpha)
    (halpha : alpha < b) (hbhalf : b < 1/2) (hr : 2 < r) (hrR : r ≤ scaleRatio b)
    (hD : broadD alpha b r ≤ d) (N : ℕ) :
    ∃ e shift : ℝ, ∃ u : ℝ → Vertex → ℝ,
      0 < e ∧ a < 1-e ∧ u 0=incomingStep N ∧
      (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
      (∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) ∧
      (∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1)) ∧
      (∀ x t, 0 ≤ t → broadClipped b r d (broadSpeed alpha b) shift e t x ≤ u t x) := by
  have hb₀ : 0 < b := lt_trans (lt_trans ha haa) halpha
  have haone : a < 1 := by linarith
  have hc := broad_D_constraints hD
  let e := clippingAllowance a alpha
  have he := clipping_allowance_properties ha haa haone
  have heone : e ≤ 1 := by dsimp [e]; linarith [he.1,he.2.2.2.1]
  have hv : 0 < broadSpeed alpha b := by
    unfold broadSpeed
    exact div_pos (sub_pos.mpr halpha) (mul_pos (by norm_num) (broad_constants_pos hb₀ hbhalf).1)
  obtain ⟨shift,_,hinit⟩ := broad_clipped_below_step (r:=r) (d:=d) (e:=e) hb₀ hbhalf (by linarith) hc.1 he.1 heone
    (broadSpeed alpha b) N
  let V := broadClipped b r d (broadSpeed alpha b) shift e
  have hVr : ∀ x t, 0 ≤ t → 0 ≤ V t x ∧ V t x ≤ 1 := by
    intro x t _
    have h := broad_clipped_range hb₀ hbhalf he.1.le heone r d (broadSpeed alpha b) shift t x
    exact ⟨h.1,h.2.trans (by linarith [he.1])⟩
  have hVac : ∀ T, 0 ≤ T → ∀ x, AbsolutelyContinuousOnInterval (fun t => V t x) 0 T := by
    intro T _ x
    exact (broad_clipped_lipschitz hb₀ hbhalf hv.le r d shift e x).lipschitzOnWith.absolutelyContinuousOnInterval
  have hVsub : ∀ x, ∀ᵐ t ∂volume, 0 ≤ t → deriv (fun s => V s x) t ≤ residual a d (V t) x := by
    intro x
    apply Filter.Eventually.of_forall
    intro t _
    apply lower_clipped_moving_subsolution ha.le hc.1.le he.1.le he.2.1 he.2.2.1 he.2.2.2.1
    · intro y s
      have h := broad_moving_range hb₀ hbhalf r d (broadSpeed alpha b) shift s y
      exact ⟨h.1.le,h.2.le⟩
    · intro y s
      exact (broad_moving_hasDerivAt hb₀ hbhalf r d (broadSpeed alpha b) shift s y).differentiableAt
    · intro y s
      exact broad_moving_subsolution hb₀ hbhalf (lt_trans ha haa).le halpha hr hrR hD shift y s
  have hVmono : ∀ x, MonotoneOn (fun t => V t x) (Set.Ici 0) :=
    fun x => (broad_clipped_monotone hb₀ hbhalf hv.le r d shift e x).monotoneOn _
  have hVlim : ∀ x, Filter.Tendsto (fun t => V t x) Filter.atTop (nhds (1-e)) :=
    fun x => broad_clipped_limit hb₀ hbhalf hv heone r d shift x
  have hUr : ∀ x, 0 ≤ incomingStep N x ∧ incomingStep N x ≤ 1 := by
    intro x
    cases x with
    | junction => norm_num [incomingStep]
    | site j n =>
      cases j with
      | incoming => simp only [incomingStep]; split <;> norm_num
      | out₁ => norm_num [incomingStep]
      | out₂ => norm_num [incomingStep]
  obtain ⟨u,hui,huc,hur,huODE⟩ := exists_global_junction_orbit ⟨ha.le,haone.le⟩ hc.1.le hUr
  have hi : ∀ x, V 0 x ≤ u 0 x := by simpa only [hui] using hinit
  have hinv := ac_moving_plateau_invades ha haone.le hc.1.le he.2.2.2.2
    hVac hVsub hVr hVmono hVlim huc huODE hur hi
  have hcmp := ac_subsolution_below_classical ⟨ha.le,haone.le⟩ hc.1.le
    hVac hVsub hVr huc huODE hur hi
  exact ⟨e,shift,u,he.1,he.2.2.2.2,hui,huc,hur,huODE,hinv,hcmp⟩

end
end Pinning.Lattice
