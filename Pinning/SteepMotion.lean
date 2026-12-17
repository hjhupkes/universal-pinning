import Pinning.SteepGraph
import Pinning.MovingPlateau
import Pinning.Matching

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem steepMoving_lipschitz {A ell c shift : ℝ}
    (hA : 0 ≤ A) (hell : 0 < ell) (hc : 0 ≤ c) (x : Vertex) :
    LipschitzWith ⟨c*(3*A/(2*ell)),mul_nonneg hc (by positivity)⟩
      (fun t => steepMoving A ell c shift t x) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have h := (steepRamp_lipschitz hA hell).dist_le_mul
    (c*s-shift+rayCoordinate x) (c*t-shift+rayCoordinate x)
  change |steepRamp A ell (c*s-shift+rayCoordinate x)-steepRamp A ell (c*t-shift+rayCoordinate x)| ≤
    (3*A/(2*ell))*|(c*s-shift+rayCoordinate x)-(c*t-shift+rayCoordinate x)| at h
  have heq : (c*s-shift+rayCoordinate x)-(c*t-shift+rayCoordinate x)=c*(s-t) := by ring
  rw [heq,abs_mul,abs_of_nonneg hc] at h
  change |steepRamp A ell (c*s-shift+rayCoordinate x)-steepRamp A ell (c*t-shift+rayCoordinate x)| ≤
    (c*(3*A/(2*ell)))*|s-t|
  convert h using 1 <;> ring

theorem steepMoving_monotone {A ell c shift : ℝ}
    (hA : 0 ≤ A) (hell : 0 < ell) (hc : 0 ≤ c) (x : Vertex) :
    Monotone (fun t => steepMoving A ell c shift t x) := by
  intro s t hst
  apply steepRamp_monotone hA hell
  have hm := mul_le_mul_of_nonneg_left hst hc
  linarith

theorem steepMoving_limit {A ell c shift : ℝ} (hell : 0 < ell) (hc : 0 < c) (x : Vertex) :
    Filter.Tendsto (fun t => steepMoving A ell c shift t x) Filter.atTop (nhds A) := by
  apply tendsto_const_nhds.congr'
  exact Filter.eventually_atTop.2 ⟨(ell+shift-rayCoordinate x)/c, fun t ht => by
    have h := (div_le_iff₀ hc).mp ht
    exact (steepRamp_plateau hell (by nlinarith)).symm⟩

theorem steepMoving_below_step {A ell c shift : ℝ} (hA : 0 ≤ A) (hA₁ : A ≤ 1)
    (hell : 0 < ell) (N : ℕ) (hshift : (N:ℝ) ≤ shift) :
    ∀ x, steepMoving A ell c shift 0 x ≤ incomingStep N x := by
  have hs₀ : 0 ≤ shift := (Nat.cast_nonneg N).trans hshift
  intro x
  cases x with
  | junction =>
    change steepRamp A ell (c*0-shift+0) ≤ 0
    rw [steepRamp_zero hell (by linarith)]
  | site j n =>
    cases j with
    | incoming =>
      by_cases hn : N ≤ n
      · simpa only [incomingStep,if_pos hn] using
          (steepMoving_range (c := c) (shift := shift) hA hell 0 (.site .incoming n)).2.trans hA₁
      · have hnat : n+1 ≤ N := by omega
        have hreal : ((n+1:ℕ):ℝ) ≤ (N:ℝ) := Nat.cast_le.mpr hnat
        push_cast at hreal
        change steepRamp A ell (c*0-shift+((n:ℝ)+1)) ≤ _
        rw [steepRamp_zero hell (by linarith)]
        simp [incomingStep,hn]
    | out₁ =>
      change steepRamp A ell (c*0-shift+-((n:ℝ)+1)) ≤ 0
      rw [steepRamp_zero hell (by have := Nat.cast_nonneg (α := ℝ) n; linarith)]
    | out₂ =>
      change steepRamp A ell (c*0-shift+-((n:ℝ)+1)) ≤ 0
      rw [steepRamp_zero hell (by have := Nat.cast_nonneg (α := ℝ) n; linarith)]

def steepSpeed (eta ell A : ℝ) : ℝ := eta*ell/(3*A)

theorem steepMoving_subsolution {a d A ell shift eta : ℝ}
    (hd : 0 ≤ d) (hA : 0 < A) (hell : 0 < ell) (hell₁ : ell < 1) (heta : 0 < eta)
    (hmargin : ∀ q ∈ Set.Icc 0 A, eta ≤ steepPoly a d A q) :
    ∀ x t, deriv (fun s => steepMoving A ell (steepSpeed eta ell A) shift s x) t ≤
      residual a d (steepMoving A ell (steepSpeed eta ell A) shift t) x := by
  have hc : 0 < steepSpeed eta ell A := by dsimp [steepSpeed]; positivity
  have hcoef : steepSpeed eta ell A*(3*A/(2*ell))=eta/2 :=
    steep_speed_coefficient (ne_of_gt hell) (ne_of_gt hA)
  intro x t
  have hr := steepMoving_range (c := steepSpeed eta ell A) (shift := shift) hA.le hell
  have hres := steepMoving_residual (c := steepSpeed eta ell A) (shift := shift)
    hd hA.le hell hell₁ hmargin t x
  by_cases hz : steepMoving A ell (steepSpeed eta ell A) shift t x=0
  · have hder : deriv (fun s => steepMoving A ell (steepSpeed eta ell A) shift s x) t=0 := by
      apply IsLocalMin.deriv_eq_zero
      exact Filter.Eventually.of_forall (fun s => by
        change steepMoving A ell (steepSpeed eta ell A) shift t x ≤
          steepMoving A ell (steepSpeed eta ell A) shift s x
        rw [hz]; exact (hr s x).1)
    rw [hder]
    exact hres.1 hz
  · have hpos := lt_of_le_of_ne (hr t x).1 (Ne.symm hz)
    have hder := norm_deriv_le_of_lipschitz (𝕜 := ℝ) (x₀ := t)
      (steepMoving_lipschitz (shift := shift) hA.le hell hc.le x)
    change |deriv (fun s => steepMoving A ell (steepSpeed eta ell A) shift s x) t| ≤
      steepSpeed eta ell A*(3*A/(2*ell)) at hder
    rw [hcoef] at hder
    exact (le_abs_self _).trans (hder.trans (by linarith [hres.2 hpos]))

end
end Pinning.Lattice
