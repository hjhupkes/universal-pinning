import Pinning.SteepRamp
import Pinning.Comparison

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def rayCoordinate : Vertex → ℝ
  | .junction => 0
  | .site .incoming n => (n:ℝ)+1
  | .site .out₁ n => -((n:ℝ)+1)
  | .site .out₂ n => -((n:ℝ)+1)

def upstream : Vertex → Vertex
  | .junction => .site .incoming 0
  | .site .incoming n => .site .incoming (n+1)
  | .site .out₁ 0 => .junction
  | .site .out₂ 0 => .junction
  | .site .out₁ (n+1) => .site .out₁ n
  | .site .out₂ (n+1) => .site .out₂ n

theorem upstream_coordinate (x : Vertex) : rayCoordinate (upstream x)=rayCoordinate x+1 := by
  cases x with
  | junction => norm_num [upstream,rayCoordinate]
  | site j n => cases j <;> cases n <;> simp [upstream,rayCoordinate,Nat.cast_add] <;> ring

/-- A single upstream neighbor at A gives the same degree-three lower bound
    at every vertex, including the exceptional first sites. -/
theorem upstream_residual_lower {a d A : ℝ} {U : Vertex → ℝ}
    (hd : 0 ≤ d) (hr : ∀ x, 0 ≤ U x) (x : Vertex) (hup : U (upstream x)=A) :
    f a (U x)+d*(A-3*U x) ≤ residual a d U x := by
  cases x with
  | junction =>
    change U (.site .incoming 0)=A at hup
    dsimp [residual,hub]
    rw [hup]
    nlinarith [mul_nonneg hd (hr (.site .out₁ 0)), mul_nonneg hd (hr (.site .out₂ 0))]
  | site j n =>
    cases j with
    | incoming =>
      cases n with
      | zero =>
        change U (.site .incoming 1)=A at hup
        dsimp [residual,ray]
        rw [hup]
        nlinarith [mul_nonneg hd (hr .junction), mul_nonneg hd (hr (.site .incoming 0))]
      | succ n =>
        change U (.site .incoming (n+2))=A at hup
        dsimp [residual,ray]
        rw [hup]
        nlinarith [mul_nonneg hd (hr (.site .incoming n)), mul_nonneg hd (hr (.site .incoming (n+1)))]
    | out₁ =>
      cases n with
      | zero =>
        change U .junction=A at hup
        dsimp [residual,ray]
        rw [hup]
        nlinarith [mul_nonneg hd (hr (.site .out₁ 0)), mul_nonneg hd (hr (.site .out₁ 1))]
      | succ n =>
        change U (.site .out₁ n)=A at hup
        dsimp [residual,ray]
        rw [hup]
        nlinarith [mul_nonneg hd (hr (.site .out₁ (n+1))), mul_nonneg hd (hr (.site .out₁ (n+2)))]
    | out₂ =>
      cases n with
      | zero =>
        change U .junction=A at hup
        dsimp [residual,ray]
        rw [hup]
        nlinarith [mul_nonneg hd (hr (.site .out₂ 0)), mul_nonneg hd (hr (.site .out₂ 1))]
      | succ n =>
        change U (.site .out₂ n)=A at hup
        dsimp [residual,ray]
        rw [hup]
        nlinarith [mul_nonneg hd (hr (.site .out₂ (n+1))), mul_nonneg hd (hr (.site .out₂ (n+2)))]

def steepMoving (A ell c shift : ℝ) (t : ℝ) (x : Vertex) : ℝ :=
  steepRamp A ell (c*t-shift+rayCoordinate x)

theorem steepMoving_range {A ell c shift : ℝ} (hA : 0 ≤ A) (hell : 0 < ell) :
    ∀ t x, 0 ≤ steepMoving A ell c shift t x ∧ steepMoving A ell c shift t x ≤ A :=
  fun t x => steepRamp_range hA hell _

theorem steepMoving_upstream {A ell c shift t : ℝ} (hell : 0 < ell) (hell₁ : ell < 1)
    (x : Vertex) (hpos : 0 < steepMoving A ell c shift t x) :
    steepMoving A ell c shift t (upstream x)=A := by
  have hp : 0 < c*t-shift+rayCoordinate x := by
    by_contra h
    have hz := steepRamp_zero (A := A) hell (le_of_not_gt h)
    exact (ne_of_gt hpos) hz
  apply steepRamp_plateau hell
  rw [upstream_coordinate]
  linarith

theorem steepMoving_residual {a d A ell c shift eta : ℝ}
    (hd : 0 ≤ d) (hA : 0 ≤ A) (hell : 0 < ell) (hell₁ : ell < 1)
    (hmargin : ∀ q ∈ Set.Icc 0 A, eta ≤ steepPoly a d A q) (t : ℝ) (x : Vertex) :
    (steepMoving A ell c shift t x=0 → 0 ≤ residual a d (steepMoving A ell c shift t) x) ∧
    (0 < steepMoving A ell c shift t x → eta ≤ residual a d (steepMoving A ell c shift t) x) := by
  have hr := steepMoving_range (c := c) (shift := shift) hA hell
  constructor
  · intro hz
    have h := residual_inf_bound (a := a) hd (fun y => (hr t y).1) x
    simpa [hz,f] using h
  · intro hp
    have h := upstream_residual_lower (a := a) hd (fun y => (hr t y).1) x
      (steepMoving_upstream hell hell₁ x hp)
    have hm := hmargin _ (hr t x)
    rw [steepPoly_is_residual] at hm
    exact hm.trans h

end
end Pinning.Lattice
