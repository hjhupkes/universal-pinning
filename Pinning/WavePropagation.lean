import Pinning.WaveData

set_option autoImplicit false
open MeasureTheory
namespace Pinning.Lattice
noncomputable section

theorem steep_ramp_propagation_tail_data {a d A ell : ℝ}
    (ha : 0 < a) (haA : a < A) (hA₁ : A < 1) (hd : 0 ≤ d)
    (hell : 0 < ell) (hell₁ : ell < 1) (heta : 0 < steepMargin a d A) (Q : Vertex → ℝ) (hQ : ∀ x, 0 ≤ Q x ∧ Q x ≤ 1)
    (hTail : ∃ N : ℕ, ∀ n ≥ N, A ≤ Q (.site .incoming n)) :
    ∃ u : ℝ → Vertex → ℝ, u 0=Q ∧
      (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
      (∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) ∧
      (∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1)) := by
  obtain ⟨N,hTail⟩ := hTail
  let c := steepSpeed (steepMargin a d A) ell A
  let V := steepMoving A ell c (N:ℝ)
  have hA : 0 < A := ha.trans haA
  have hcpos : 0 < c := by dsimp [c,steepSpeed]; positivity
  have ha' : 0 ≤ a ∧ a ≤ 1 := ⟨ha.le,by linarith⟩
  have hVr : ∀ x t, 0 ≤ t → 0 ≤ V t x ∧ V t x ≤ 1 := by
    intro x t _
    exact ⟨(steepMoving_range hA.le hell t x).1, (steepMoving_range hA.le hell t x).2.trans hA₁.le⟩
  have hVac : ∀ T, 0 ≤ T → ∀ x, AbsolutelyContinuousOnInterval (fun t => V t x) 0 T := by
    intro T _ x
    exact (steepMoving_lipschitz hA.le hell hcpos.le x).lipschitzOnWith.absolutelyContinuousOnInterval
  have hVsub : ∀ x, ∀ᵐ t ∂volume, 0 ≤ t → deriv (fun s => V s x) t ≤ residual a d (V t) x := by
    intro x
    exact Filter.Eventually.of_forall (fun t _ => steepMoving_subsolution hd hA hell hell₁ heta
      (steepMargin_bound hA.le) x t)
  have hVmono : ∀ x, MonotoneOn (fun t => V t x) (Set.Ici 0) :=
    fun x => (steepMoving_monotone hA.le hell hcpos.le x).monotoneOn _
  have hVlim : ∀ x, Filter.Tendsto (fun t => V t x) Filter.atTop (nhds A) :=
    fun x => steepMoving_limit hell hcpos x
  have hinit : ∀ x, V 0 x ≤ incomingStep N x := steepMoving_below_step hA.le hA₁.le hell N le_rfl
  have hinitQ : ∀ x, V 0 x ≤ Q x := capped_profile_below_incoming_data
    (fun x => (hQ x).1) hinit
    (fun x => (steepMoving_range hA.le hell 0 x).2) hTail
  obtain ⟨u,hui,huc,hur,huODE⟩ := exists_global_junction_orbit ha' hd hQ
  have hi : ∀ x, V 0 x ≤ u 0 x := by simpa only [hui] using hinitQ
  have hinv := ac_moving_plateau_invades ha ha'.2 hd haA hVac hVsub hVr hVmono hVlim huc huODE hur hi
  have hcmp := ac_subsolution_below_classical ha' hd hVac hVsub hVr huc huODE hur hi
  exact ⟨u,hui,huc,hur,huODE,hinv⟩

theorem broad_profile_propagation_tail_data {a alpha b r d : ℝ} (ha : 0 < a) (haa : a < alpha)
    (halpha : alpha < b) (hbhalf : b < 1/2) (hr : 2 < r) (hrR : r ≤ scaleRatio b)
    (hD : broadD alpha b r ≤ d) (Q : Vertex → ℝ) (hQ : ∀ x, 0 ≤ Q x ∧ Q x ≤ 1)
    (hTail : ∃ N : ℕ, ∀ n ≥ N, 1-clippingAllowance a alpha ≤ Q (.site .incoming n)) :
    ∃ e shift : ℝ, ∃ u : ℝ → Vertex → ℝ,
      0 < e ∧ a < 1-e ∧ u 0=Q ∧
      (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
      (∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) ∧
      (∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1)) ∧
      (∀ x t, 0 ≤ t → broadClipped b r d (broadSpeed alpha b) shift e t x ≤ u t x) := by
  obtain ⟨N,hTail⟩ := hTail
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
  have hinitQ : ∀ x, V 0 x ≤ Q x := capped_profile_below_incoming_data
    (fun x => (hQ x).1) hinit
    (fun x => (broad_clipped_range hb₀ hbhalf he.1.le heone r d (broadSpeed alpha b) shift 0 x).2) hTail
  obtain ⟨u,hui,huc,hur,huODE⟩ := exists_global_junction_orbit ⟨ha.le,haone.le⟩ hc.1.le hQ
  have hi : ∀ x, V 0 x ≤ u 0 x := by simpa only [hui] using hinitQ
  have hinv := ac_moving_plateau_invades ha haone.le hc.1.le he.2.2.2.2
    hVac hVsub hVr hVmono hVlim huc huODE hur hi
  have hcmp := ac_subsolution_below_classical ⟨ha.le,haone.le⟩ hc.1.le
    hVac hVsub hVr huc huODE hur hi
  exact ⟨e,shift,u,he.1,he.2.2.2.2,hui,huc,hur,huODE,hinv,hcmp⟩

theorem strict_broad_profile_propagation_tail_data {a alpha b r d nu : ℝ}
    (ha : 0 < a) (haa : a ≤ alpha) (halpha : alpha < 1)
    (hb₀ : 0 < b) (hbhalf : b < 1/2) (hr : 0 ≤ r) (hd : 0 < d) (hnu : 0 < nu)
    (hmargin : ∀ shift x t, nu*broadVelocity b (nu/2*t-shift+broadOffset r d x) ≤
      residual alpha d (broadMoving b r d (nu/2) shift t) x)
    (Q : Vertex → ℝ) (hQ : ∀ x, 0 ≤ Q x ∧ Q x ≤ 1)
    (hTail : ∃ N : ℕ, ∀ n ≥ N, 1-strictClipAllowance alpha (nu/2) (broadm b) ≤ Q (.site .incoming n)) :
    ∃ e shift : ℝ, ∃ u : ℝ → Vertex → ℝ,
      0 < e ∧ a < 1-e ∧ u 0 = Q ∧
      (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
      (∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) ∧
      (∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1)) ∧
      (∀ x t, 0 ≤ t → broadClipped b r d (nu/2) shift e t x ≤ u t x) := by
  obtain ⟨N,hTail⟩ := hTail
  have halpha₀ := ha.trans_le haa
  have haone : a < 1 := haa.trans_lt halpha
  let e := strictClipAllowance alpha (nu/2) (broadm b)
  have he := strict_clip_allowance_properties halpha₀ halpha (show 0 < nu/2 by linarith)
    (broad_constants_pos hb₀ hbhalf).2
  have heone : e ≤ 1 := by dsimp [e]; linarith [he.1,he.2.2.2.2.2]
  have hplateau : a < 1-e := haa.trans_lt he.2.2.2.2.2
  have hcorner : 0 ≤ strictClipCorner alpha := by
    unfold strictClipCorner; positivity
  obtain ⟨shift,_,hinit⟩ := broad_clipped_below_step (r:=r) (d:=d) (e:=e)
    hb₀ hbhalf hr hd he.1 heone (nu/2) N
  let V := broadClipped b r d (nu/2) shift e
  have hVr : ∀ x t, 0 ≤ t → 0 ≤ V t x ∧ V t x ≤ 1 := by
    intro x t _
    have h := broad_clipped_range hb₀ hbhalf he.1.le heone r d (nu/2) shift t x
    exact ⟨h.1,h.2.trans (by linarith [he.1])⟩
  have hVac : ∀ T, 0 ≤ T → ∀ x, AbsolutelyContinuousOnInterval (fun t => V t x) 0 T := by
    intro T _ x
    exact (broad_clipped_lipschitz hb₀ hbhalf (show 0 ≤ nu/2 by linarith) r d shift e x).lipschitzOnWith.absolutelyContinuousOnInterval
  have hVsub : ∀ x, ∀ᵐ t ∂volume, 0 ≤ t → deriv (fun s => V s x) t ≤ residual a d (V t) x := by
    intro x
    apply Filter.Eventually.of_forall
    intro t _
    apply strict_clipped_moving_subsolution (V:=fun s y =>
      broadVelocity b (nu/2*s-shift+broadOffset r d y))
      ha.le haa halpha.le hd.le he.1.le hcorner he.2.1 he.2.2.2.1 he.2.2.2.2.1
      (show 0 ≤ nu/2 by linarith) (broad_constants_pos hb₀ hbhalf).2.le he.2.2.1
    · intro y s
      have h := broad_moving_range hb₀ hbhalf r d (nu/2) shift s y
      exact ⟨h.1.le,h.2.le⟩
    · intro y s
      have h := (broad_profile_weighted_slope
        (s:=nu/2*s-shift+broadOffset r d y) hb₀ hbhalf).1
      rw [(broad_profile_calculus hb₀ hbhalf _).1.deriv] at h
      exact h
    · intro y s
      exact (broad_moving_hasDerivAt hb₀ hbhalf r d (nu/2) shift s y).differentiableAt
    · intro y s
      rw [(broad_moving_hasDerivAt hb₀ hbhalf r d (nu/2) shift s y).deriv]
      have h := hmargin shift y s
      linarith
  have hVmono : ∀ x, MonotoneOn (fun t => V t x) (Set.Ici 0) :=
    fun x => (broad_clipped_monotone hb₀ hbhalf (show 0 ≤ nu/2 by linarith) r d shift e x).monotoneOn _
  have hVlim : ∀ x, Filter.Tendsto (fun t => V t x) Filter.atTop (nhds (1-e)) :=
    fun x => broad_clipped_limit hb₀ hbhalf (show 0 < nu/2 by linarith) heone r d shift x
  have hinitQ : ∀ x, V 0 x ≤ Q x := capped_profile_below_incoming_data
    (fun x => (hQ x).1) hinit
    (fun x => (broad_clipped_range hb₀ hbhalf he.1.le heone r d (nu/2) shift 0 x).2) hTail
  obtain ⟨u,hui,huc,hur,huODE⟩ := exists_global_junction_orbit ⟨ha.le,haone.le⟩ hd.le hQ
  have hi : ∀ x, V 0 x ≤ u 0 x := by simpa only [hui] using hinitQ
  have hinv := ac_moving_plateau_invades ha haone.le hd.le hplateau
    hVac hVsub hVr hVmono hVlim huc huODE hur hi
  have hcmp := ac_subsolution_below_classical ⟨ha.le,haone.le⟩ hd.le
    hVac hVsub hVr huc huODE hur hi
  exact ⟨e,shift,u,he.1,hplateau,hui,huc,hur,huODE,hinv,hcmp⟩

theorem merging_high_propagation_tail_data {c alpha b d : ℝ} (hc : 0 < c) (hca : c < alpha)
    (halpha : alpha < b) (hbhalf : b < 1/2) (hD : mergingD alpha b ≤ d) (Q : Vertex → ℝ) (hQ : ∀ x, 0 ≤ Q x ∧ Q x ≤ 1)
    (hTail : ∃ N : ℕ, ∀ n ≥ N, (1-clippingAllowance c alpha ≤ Q (.site .out₁ n) ∧ 1-clippingAllowance c alpha ≤ Q (.site .out₂ n))) :
    ∃ e shift : ℝ, ∃ z : ℝ → Vertex → ℝ,
      0 < e ∧ c < 1-e ∧ z 0=Q ∧
      (∀ x, ContinuousOn (fun t => z t x) (Set.Ici 0)) ∧
      (∀ x t, 0 ≤ t → 0 ≤ z t x ∧ z t x ≤ 1) ∧
      (∀ x t, 0 < t → HasDerivAt (fun s => z s x) (residual c d (z t) x) t) ∧
      (∀ x, Filter.Tendsto (fun t => z t x) Filter.atTop (nhds 1)) ∧
      (∀ x t, 0 ≤ t → mergingClipped b d (broadSpeed alpha b) shift e t x ≤ z t x) := by
  obtain ⟨N,hTail⟩ := hTail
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
    hb₀ hbhalf hdc.1 he.1 heone (broadSpeed alpha b) N N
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
  have hiQ : ∀ x, V 0 x ≤ Q x := capped_profile_below_merging_data
    (fun x => (hQ x).1) hi
    (fun x => (broad_clipped_range hb₀ hbhalf he.1.le heone 1 d
      (broadSpeed alpha b) shift 0 (mergingVertex x)).2) hTail
  obtain ⟨z,hzi,hzc,hzr,hzODE⟩ := exists_global_junction_orbit ⟨hc.le,hcone.le⟩ hdc.1.le
    hQ
  have hini : ∀ x, V 0 x ≤ z 0 x := by simpa only [hzi] using hiQ
  have hinv := ac_moving_plateau_invades hc hcone.le hdc.1.le he.2.2.2.2
    hVac hVsub hVr hVm hVl hzc hzODE hzr hini
  have hcmp := ac_subsolution_below_classical ⟨hc.le,hcone.le⟩ hdc.1.le hVac hVsub hVr hzc hzODE hzr hini
  exact ⟨e,shift,z,he.1,he.2.2.2.2,hzi,hzc,hzr,hzODE,hinv,hcmp⟩

end
end Pinning.Lattice
