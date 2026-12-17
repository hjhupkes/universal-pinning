import Pinning.Lifting
import Mathlib.Analysis.Calculus.LocalExtr.Basic

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def lowerClip (U : Vertex → ℝ) (e : ℝ) (x : Vertex) := max 0 (U x-e)
def clippingAllowance (a alpha : ℝ) := min ((alpha-a)/3) (min (a/4) ((1-a)/4))

theorem lower_shift_reaction {a alpha u e : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u ∧ u ≤ 1)
    (he : 0 ≤ e) (hgap : 3*e ≤ alpha-a) (hea : 4*e ≤ a) (heone : 4*e ≤ 1-a) :
    f alpha u ≤ f a (u-e) := by
  have h := shift_reaction (a:=1-a) (c:=1-alpha) (u:=1-u) (e:=e)
    (by linarith) (by linarith [hu.2]) (by linarith [hu.1]) he (by linarith) heone (by linarith)
  rw [show 1-u+e = 1-(u-e) by ring,reflection,reflection] at h
  rw [show 1-(1-a)=a by ring,show 1-(1-alpha)=alpha by ring] at h
  linarith

theorem lower_clipped_ray {a alpha d l u r e : ℝ} (hd : 0 ≤ d)
    (hr : f alpha u ≤ f a (u-e)) (he : e ≤ u) :
    ray alpha d l u r ≤ ray a d (max 0 (l-e)) (max 0 (u-e)) (max 0 (r-e)) := by
  rw [max_eq_right (sub_nonneg.mpr he)]
  have hl := le_max_right 0 (l-e)
  have hr' := le_max_right 0 (r-e)
  have hdiff := mul_nonneg hd (show 0 ≤ max 0 (l-e)-(l-e)+max 0 (r-e)-(r-e) by linarith)
  dsimp [ray] at *
  nlinarith

theorem lower_clipped_hub {a alpha d i o₁ o₂ u e : ℝ} (hd : 0 ≤ d)
    (hr : f alpha u ≤ f a (u-e)) (he : e ≤ u) :
    hub alpha d i o₁ o₂ u ≤
      hub a d (max 0 (i-e)) (max 0 (o₁-e)) (max 0 (o₂-e)) (max 0 (u-e)) := by
  rw [max_eq_right (sub_nonneg.mpr he)]
  have h₁ := le_max_right 0 (i-e)
  have h₂ := le_max_right 0 (o₁-e)
  have h₃ := le_max_right 0 (o₂-e)
  have hdiff := mul_nonneg hd (show 0 ≤ max 0 (i-e)-(i-e)+max 0 (o₁-e)-(o₁-e)+
    max 0 (o₂-e)-(o₂-e) by linarith)
  dsimp [hub] at *
  nlinarith

theorem lower_clipped_residual {a alpha d e : ℝ} {U : Vertex → ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e) (hgap : 3*e ≤ alpha-a)
    (hea : 4*e ≤ a) (heone : 4*e ≤ 1-a)
    (hU : ∀ x, 0 ≤ U x ∧ U x ≤ 1) (x : Vertex) (hpos : e ≤ U x) :
    residual alpha d U x ≤ residual a d (lowerClip U e) x := by
  have hr := lower_shift_reaction ha (hU x) he hgap hea heone
  cases x with
  | junction => exact lower_clipped_hub hd hr hpos
  | site j n => cases n <;> exact lower_clipped_ray hd hr hpos

theorem nonnegative_residual_at_zero {a d : ℝ} {U : Vertex → ℝ}
    (hd : 0 ≤ d) (hU : ∀ x, 0 ≤ U x) (x : Vertex) (hz : U x=0) :
    0 ≤ residual a d U x := by
  cases x with
  | junction =>
    simpa [residual,hub,hz,f] using mul_nonneg hd
      (add_nonneg (add_nonneg (hU (.site .incoming 0)) (hU (.site .out₁ 0))) (hU (.site .out₂ 0)))
  | site j n =>
    cases n with
    | zero => simpa [residual,ray,hz,f] using mul_nonneg hd (add_nonneg (hU .junction) (hU (.site j 1)))
    | succ n =>
      simpa [residual,ray,hz,f] using mul_nonneg hd
        (add_nonneg (hU (.site j n)) (hU (.site j (n+2))))

theorem lower_clipped_moving_subsolution {a alpha d e : ℝ} {W : ℝ → Vertex → ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e) (hgap : 3*e ≤ alpha-a)
    (hea : 4*e ≤ a) (heone : 4*e ≤ 1-a)
    (hWr : ∀ x t, 0 ≤ W t x ∧ W t x ≤ 1)
    (hWd : ∀ x t, DifferentiableAt ℝ (fun s => W s x) t)
    (hWs : ∀ x t, deriv (fun s => W s x) t ≤ residual alpha d (W t) x)
    (x : Vertex) (t : ℝ) :
    deriv (fun s => lowerClip (W s) e x) t ≤ residual a d (lowerClip (W t) e) x := by
  by_cases hpos : e < W t x
  · have hdW := ((hWd x t).hasDerivAt).sub_const e
    have heq : ∀ᶠ s in nhds t, lowerClip (W s) e x = W s x-e := by
      filter_upwards [(hWd x t).continuousAt.eventually (Ioi_mem_nhds hpos)] with s hs
      change e < W s x at hs
      exact max_eq_right (sub_nonneg.mpr hs.le)
    rw [(hdW.congr_of_eventuallyEq heq).deriv]
    exact (hWs x t).trans (lower_clipped_residual ha hd he hgap hea heone
      (fun y => hWr y t) x hpos.le)
  · have hz : lowerClip (W t) e x=0 := max_eq_left (by linarith)
    have hder : deriv (fun s => lowerClip (W s) e x) t=0 := by
      apply IsLocalMin.deriv_eq_zero
      exact Filter.Eventually.of_forall (fun s => by
        change lowerClip (W t) e x ≤ lowerClip (W s) e x
        rw [hz]; exact le_max_left _ _)
    rw [hder]
    exact nonnegative_residual_at_zero hd (fun y => le_max_left _ _) x hz

theorem clipping_allowance_properties {a alpha : ℝ} (ha : 0 < a) (haa : a < alpha)
    (haone : a < 1) :
    0 < clippingAllowance a alpha ∧
      3*clippingAllowance a alpha ≤ alpha-a ∧ 4*clippingAllowance a alpha ≤ a ∧
      4*clippingAllowance a alpha ≤ 1-a ∧ a < 1-clippingAllowance a alpha := by
  have h₁ := min_le_left ((alpha-a)/3) (min (a/4) ((1-a)/4))
  have h₂ := (min_le_right ((alpha-a)/3) (min (a/4) ((1-a)/4))).trans (min_le_left _ _)
  have h₃ := (min_le_right ((alpha-a)/3) (min (a/4) ((1-a)/4))).trans (min_le_right _ _)
  have hp : 0 < clippingAllowance a alpha := by unfold clippingAllowance; positivity
  dsimp [clippingAllowance] at *
  exact ⟨hp,by linarith,by linarith,by linarith,by linarith⟩

end
end Pinning.Lattice
