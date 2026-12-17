import Pinning.SharpMargins
import Pinning.BroadScalarSlope
import Pinning.StrictPropagation
import Pinning.BroadUniform

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def SharpProfileBounds (b M P Gamma Theta : ℝ) : Prop :=
  (∀ u, 0 < u → u < 1 → u ≠ b → broadSlope b u ≤ M*weight u) ∧
  (∀ u, 0 < u → u < 1 → u ≠ b → |deriv (broadSlope b) u| ≤ P) ∧
  (∀ s, s ≠ 0 → -Gamma*broadVelocity b s ≤ iteratedDeriv 4 (broadProfile b) s) ∧
  (∀ u, 0 < u → u < 1 → u ≠ b → |broadScalarScale b u*f' b u| ≤ Theta)

theorem sharp_actual_profile_bounds {b M P Gamma Theta : ℝ}
    (hb₀ : 0 < b) (hbhalf : b < 1/2) (hP : 0 ≤ P)
    (hbound : SharpProfileBounds b M P Gamma Theta) :
    (∀ s, broadVelocity b s ≤ M*weight (broadProfile b s)) ∧
    (∀ s, |broadAcceleration b s| ≤ P*broadVelocity b s) ∧
    (∀ s, s ≠ 0 → |broadCurvatureScale b s*f' b (broadProfile b s)| ≤ Theta) := by
  refine ⟨?_,broad_curvature_of_scalar_derivative_bound hb₀ hbhalf hP hbound.2.1,?_⟩
  · intro s
    rw [broad_velocity_equals_slope hb₀ hbhalf]
    have hu := broad_profile_range (s:=s) hb₀ hbhalf
    exact broad_slope_bound_extends_join hb₀ hbhalf hbound.1 _ hu.1 hu.2.1
  · intro s hs
    have hu := broad_profile_range (s:=s) hb₀ hbhalf
    have hub : broadProfile b s ≠ b := by
      intro h; apply hs
      exact (broad_profile_strictMono hb₀ hbhalf).injective
        (h.trans (broad_profile_initial hb₀ hbhalf).symm)
    rw [← broad_scalar_scale_on_profile hb₀ hbhalf]
    exact hbound.2.2.2 _ hu.1 hu.2.1 hub

theorem sharp_moving_margin {alpha b M P Gamma Theta r d nu : ℝ}
    (hb₀ : 0 < b) (hbhalf : b < 1/2) (halpha : alpha ≤ b)
    (hM : 0 < M) (hP : 0 ≤ P) (hGamma : 0 ≤ Gamma) (hTheta : 0 ≤ Theta)
    (hbound : SharpProfileBounds b M P Gamma Theta)
    (hr : 2 < r) (hrR : r < scaleRatio b) (hd : 0 < d)
    (hmargin : nu ≤ sharpRayMargin alpha b M P Gamma r d ∧
      nu ≤ sharpHubMargin alpha b M P Theta r d)
    (shift : ℝ) (x : Vertex) (t : ℝ) :
    nu*broadVelocity b (nu/2*t-shift+broadOffset r d x) ≤
      residual alpha d (broadMoving b r d (nu/2) shift t) x := by
  have hb := sharp_actual_profile_bounds hb₀ hbhalf hP hbound
  have hRay (s lambda : ℝ) (hl : 1 ≤ lambda) (hlr : lambda ≤ r) :
      nu*broadVelocity b s ≤ ray alpha d
        (broadProfile b (s-lambda/Real.sqrt d)) (broadProfile b s)
        (broadProfile b (s+lambda/Real.sqrt d)) := by
    exact (mul_le_mul_of_nonneg_right hmargin.1
      (broad_profile_range (s:=s) hb₀ hbhalf).2.2.le).trans
      (sharp_ray_margin hb₀ hbhalf halpha hM hP hGamma hb.1 hb.2.1 hbound.2.2.1 hl hlr hrR.le hd)
  cases x with
  | junction =>
    have h := (mul_le_mul_of_nonneg_right hmargin.2
      (broad_profile_range (s:=nu/2*t-shift) hb₀ hbhalf).2.2.le).trans
      (sharp_hub_margin hb₀ hbhalf halpha hM hP hTheta hb.1 hb.2.1 hb.2.2 hr hrR hd)
    simpa [residual,broadMoving,broadOffset,sub_eq_add_neg] using h
  | site j n =>
    rw [broad_moving_site_residual]
    cases j with
    | incoming => exact hRay _ r (by linarith) le_rfl
    | out₁ => exact hRay _ 1 le_rfl (by linarith)
    | out₂ => exact hRay _ 1 le_rfl (by linarith)

theorem sharp_profile_propagation {a alpha b M P Gamma Theta r D d nu : ℝ}
    (ha : 0 < a) (haa : a ≤ alpha) (halpha : alpha < b) (hbhalf : b < 1/2)
    (hM : 0 < M) (hP : 0 ≤ P) (hGamma : 0 ≤ Gamma) (hTheta : 0 ≤ Theta)
    (hbound : SharpProfileBounds b M P Gamma Theta)
    (hr : 2 < r) (hrR : r < scaleRatio b) (hD : 0 < D) (hd : D ≤ d) (hnu : 0 < nu)
    (hmargin : nu ≤ sharpRayMargin alpha b M P Gamma r D ∧
      nu ≤ sharpHubMargin alpha b M P Theta r D) (N : ℕ) :
    ∃ e shift : ℝ, ∃ u : ℝ → Vertex → ℝ,
      0 < e ∧ a < 1-e ∧ u 0 = incomingStep N ∧
      (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
      (∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) ∧
      (∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1)) ∧
      (∀ x t, 0 ≤ t → broadClipped b r d (nu/2) shift e t x ≤ u t x) := by
  have hb₀ : 0 < b := (ha.trans_le haa).trans halpha
  have hm := sharp_margins_monotone (alpha:=alpha) (b:=b) (M:=M)
    hr.le hP hGamma hTheta hD hd
  apply strict_broad_profile_propagation ha haa (show alpha < 1 by linarith)
    hb₀ hbhalf (show 0 ≤ r by linarith) (hD.trans_le hd) hnu
  intro shift x t
  exact sharp_moving_margin hb₀ hbhalf halpha.le hM hP hGamma hTheta hbound hr hrR
    (hD.trans_le hd) ⟨hmargin.1.trans hm.1,hmargin.2.trans hm.2⟩ shift x t

theorem sharp_diffusion_halfline_invades {alpha b M P Gamma Theta r D nu : ℝ}
    (halpha₀ : 0 < alpha) (halpha : alpha < b) (hbhalf : b < 1/2)
    (hM : 0 < M) (hP : 0 ≤ P) (hGamma : 0 ≤ Gamma) (hTheta : 0 ≤ Theta)
    (hbound : SharpProfileBounds b M P Gamma Theta)
    (hr : 2 < r) (hrR : r < scaleRatio b) (hD : 0 < D) (hnu : 0 < nu)
    (hmargin : nu ≤ sharpRayMargin alpha b M P Gamma r D ∧
      nu ≤ sharpHubMargin alpha b M P Theta r D) :
    ∀ a d, 0 < a → a ≤ alpha → D ≤ d → ∀ N, IncomingInvasion a d N := by
  intro a d ha haa hd N
  obtain ⟨e,shift,u,_,_,hui,huc,hur,huode,hinv,_⟩ := sharp_profile_propagation ha haa halpha
    hbhalf hM hP hGamma hTheta hbound hr hrR hD hd hnu hmargin N
  exact ⟨u,hui,huc,hur,huode,hinv⟩

end
end Pinning.Lattice
