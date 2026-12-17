import Pinning.StrictClipping
import Pinning.BroadPropagation

set_option autoImplicit false
open MeasureTheory
namespace Pinning.Lattice
noncomputable section

theorem strict_broad_profile_propagation {a alpha b r d nu : ℝ}
    (ha : 0 < a) (haa : a ≤ alpha) (halpha : alpha < 1)
    (hb₀ : 0 < b) (hbhalf : b < 1/2) (hr : 0 ≤ r) (hd : 0 < d) (hnu : 0 < nu)
    (hmargin : ∀ shift x t, nu*broadVelocity b (nu/2*t-shift+broadOffset r d x) ≤
      residual alpha d (broadMoving b r d (nu/2) shift t) x)
    (N : ℕ) :
    ∃ e shift : ℝ, ∃ u : ℝ → Vertex → ℝ,
      0 < e ∧ a < 1-e ∧ u 0 = incomingStep N ∧
      (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
      (∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) ∧
      (∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1)) ∧
      (∀ x t, 0 ≤ t → broadClipped b r d (nu/2) shift e t x ≤ u t x) := by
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
  have hUr : ∀ x, 0 ≤ incomingStep N x ∧ incomingStep N x ≤ 1 := by
    intro x
    cases x with
    | junction => norm_num [incomingStep]
    | site j n =>
      cases j with
      | incoming => simp only [incomingStep]; split <;> norm_num
      | out₁ => norm_num [incomingStep]
      | out₂ => norm_num [incomingStep]
  obtain ⟨u,hui,huc,hur,huODE⟩ := exists_global_junction_orbit ⟨ha.le,haone.le⟩ hd.le hUr
  have hi : ∀ x, V 0 x ≤ u 0 x := by simpa only [hui] using hinit
  have hinv := ac_moving_plateau_invades ha haone.le hd.le hplateau
    hVac hVsub hVr hVmono hVlim huc huODE hur hi
  have hcmp := ac_subsolution_below_classical ⟨ha.le,haone.le⟩ hd.le
    hVac hVsub hVr huc huODE hur hi
  exact ⟨e,shift,u,he.1,hplateau,hui,huc,hur,huODE,hinv,hcmp⟩

end
end Pinning.Lattice
