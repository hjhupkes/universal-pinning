import Pinning.WavePropagation
import Pinning.BroadFinitePropagation
import Pinning.SharpPropagation

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def HighTailInvasion (a d H : ℝ) : Prop :=
  ∀ Q : Vertex → ℝ, (∀ x, 0 ≤ Q x ∧ Q x ≤ 1) →
    (∃ N : ℕ, ∀ n ≥ N, H ≤ Q (.site .incoming n)) →
    ∃ u, IsGlobalJunctionOrbit a d Q u ∧
      ∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1)

theorem high_tail_criterion_incoming_waves {a d H : ℝ}
    (h : HighTailInvasion a d H) (hH : H < 1) (Q : Vertex → ℝ)
    (hQ : ∀ x, 0 ≤ Q x ∧ Q x ≤ 1)
    (hlim : Filter.Tendsto (fun n => Q (.site .incoming n)) Filter.atTop (nhds 1)) :
    ∃ u, IsGlobalJunctionOrbit a d Q u ∧
      ∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1) :=
  h Q hQ (incoming_limit_one_exceeds_cap hH hlim)

theorem high_tail_criterion_incoming_liminf {a d H : ℝ}
    (h : HighTailInvasion a d H) (Q : Vertex → ℝ)
    (hQ : ∀ x, 0 ≤ Q x ∧ Q x ≤ 1)
    (hlim : H < Filter.liminf (fun n => Q (.site .incoming n)) Filter.atTop) :
    ∃ u, IsGlobalJunctionOrbit a d Q u ∧
      ∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1) :=
  h Q hQ (incoming_liminf_exceeds_cap (fun x => (hQ x).1) hlim)

theorem steep_high_tail_criterion {a d A : ℝ}
    (ha : 0 < a) (haA : a < A) (hA : A < 1) (hd : 0 ≤ d)
    (heta : 0 < steepMargin a d A) : HighTailInvasion a d A := by
  intro Q hQ ht
  obtain ⟨u,hi,hc,hr,hODE,hl⟩ := steep_ramp_propagation_tail_data
    ha haA hA hd (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1) heta Q hQ ht
  exact ⟨u,⟨hi,hc,hr,hODE⟩,hl⟩

theorem broad_high_tail_criterion {a alpha b r d : ℝ}
    (ha : 0 < a) (haa : a < alpha) (halpha : alpha < b) (hb : b < 1/2)
    (hr : 2 < r) (hrR : r ≤ scaleRatio b) (hD : broadD alpha b r ≤ d) :
    a < 1-clippingAllowance a alpha ∧ 1-clippingAllowance a alpha < 1 ∧
      HighTailInvasion a d (1-clippingAllowance a alpha) := by
  have he := clipping_allowance_properties ha haa (show a < 1 by linarith)
  refine ⟨he.2.2.2.2,by linarith [he.1],?_⟩
  intro Q hQ ht
  obtain ⟨_,_,u,_,_,hi,hc,hu,hODE,hl,_⟩ :=
    broad_profile_propagation_tail_data ha haa halpha hb hr hrR hD Q hQ ht
  exact ⟨u,⟨hi,hc,hu,hODE⟩,hl⟩

theorem strict_broad_high_tail_criterion {a alpha b r d nu : ℝ}
    (ha : 0 < a) (haa : a ≤ alpha) (halpha : alpha < 1)
    (hb0 : 0 < b) (hb : b < 1/2) (hr : 0 ≤ r) (hd : 0 < d) (hnu : 0 < nu)
    (hm : ∀ shift x t, nu*broadVelocity b (nu/2*t-shift+broadOffset r d x) ≤
      residual alpha d (broadMoving b r d (nu/2) shift t) x) :
    a < 1-strictClipAllowance alpha (nu/2) (broadm b) ∧
      1-strictClipAllowance alpha (nu/2) (broadm b) < 1 ∧
      HighTailInvasion a d (1-strictClipAllowance alpha (nu/2) (broadm b)) := by
  have he := strict_clip_allowance_properties (ha.trans_le haa) halpha
    (show 0 < nu/2 by linarith) (broad_constants_pos hb0 hb).2
  refine ⟨haa.trans_lt he.2.2.2.2.2,by linarith [he.1],?_⟩
  intro Q hQ ht
  obtain ⟨_,_,u,_,_,hi,hc,hu,hODE,hl,_⟩ :=
    strict_broad_profile_propagation_tail_data ha haa halpha hb0 hb hr hd hnu hm Q hQ ht
  exact ⟨u,⟨hi,hc,hu,hODE⟩,hl⟩

theorem finite_scalar_high_tail_criterion {a alpha b r d : ℝ}
    (ha : 0 < a) (haa : a ≤ alpha) (halpha : alpha < b)
    (hb0 : 0 < b) (hb : b < 1/2) (hr : 0 ≤ r) (hd : 0 < d)
    (hnu : 0 < broadScalarMinimum alpha b r d) :
    ∃ H : ℝ, a < H ∧ H < 1 ∧ HighTailInvasion a d H := by
  exact ⟨_,strict_broad_high_tail_criterion ha haa (by linarith) hb0 hb hr hd hnu
    (fun shift x t => broad_finite_graph_margin hb0 hb alpha r d _ shift t x)⟩

theorem sharp_high_tail_criterion {a alpha b M P Gamma Theta r D d nu : ℝ}
    (ha : 0 < a) (haa : a ≤ alpha) (halpha : alpha < b) (hb : b < 1/2)
    (hM : 0 < M) (hP : 0 ≤ P) (hGamma : 0 ≤ Gamma) (hTheta : 0 ≤ Theta)
    (hbound : SharpProfileBounds b M P Gamma Theta)
    (hr : 2 < r) (hrR : r < scaleRatio b) (hD : 0 < D) (hd : D ≤ d) (hnu : 0 < nu)
    (hmargin : nu ≤ sharpRayMargin alpha b M P Gamma r D ∧
      nu ≤ sharpHubMargin alpha b M P Theta r D) :
    ∃ H : ℝ, a < H ∧ H < 1 ∧ HighTailInvasion a d H := by
  have hb0 : 0 < b := (ha.trans_le haa).trans halpha
  have hm := sharp_margins_monotone (alpha:=alpha) (b:=b) (M:=M)
    hr.le hP hGamma hTheta hD hd
  refine ⟨_,strict_broad_high_tail_criterion (r:=r) (d:=d) (nu:=nu) ha haa (by linarith) hb0 hb (by linarith)
    (hD.trans_le hd) hnu ?_⟩
  intro shift x t
  exact sharp_moving_margin hb0 hb halpha.le hM hP hGamma hTheta hbound hr hrR
    (hD.trans_le hd) ⟨hmargin.1.trans hm.1,hmargin.2.trans hm.2⟩ shift x t

theorem merging_low_tail_criterion {a alpha b d : ℝ}
    (ha : 0 < 1-a) (haa : 1-a < alpha) (halpha : alpha < b) (hb : b < 1/2)
    (hD : mergingD alpha b ≤ d) :
    ∃ H : ℝ, 1-a < H ∧ H < 1 ∧ ∀ Q : Vertex → ℝ,
      (∀ x, 0 ≤ Q x ∧ Q x ≤ 1) →
      (∃ N : ℕ, ∀ n ≥ N, H ≤ 1-Q (.site .out₁ n) ∧ H ≤ 1-Q (.site .out₂ n)) →
      ∃ u, IsGlobalJunctionOrbit a d Q u ∧
        ∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 0) := by
  have he := clipping_allowance_properties ha haa (show 1-a < 1 by linarith)
  refine ⟨1-clippingAllowance (1-a) alpha,he.2.2.2.2,by linarith [he.1],?_⟩
  intro Q hQ ht
  apply invading_orbit_reflection
  have hr : ∀ x, 0 ≤ 1-Q x ∧ 1-Q x ≤ 1 := by
    intro x; constructor <;> linarith [(hQ x).1,(hQ x).2]
  obtain ⟨_,_,z,_,_,hi,hc,hu,hODE,hl,_⟩ :=
    merging_high_propagation_tail_data ha haa halpha hb hD (fun x => 1-Q x) hr ht
  exact ⟨z,⟨hi,hc,hu,hODE⟩,hl⟩

end
end Pinning.Lattice
