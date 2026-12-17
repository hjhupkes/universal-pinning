import Pinning.BroadHub
import Pinning.Graph

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def broadSpeed (alpha b : ℝ) := (b-alpha)/(4*broadM b)
def broadD (alpha b r : ℝ) := max 1 (max (r^2)
  (max (r^4*broadK b*Real.exp (broadM b)/(3*(b-alpha)))
    (((broadP b*Real.exp (broadP b)*(r^2+2)/2+alpha/broadm b+broadSpeed alpha b)/(r-2))^2)))
def broadOffset (r d : ℝ) : Vertex → ℝ
  | .junction => 0
  | .site .incoming n => r*((n:ℝ)+1)/Real.sqrt d
  | .site .out₁ n => -(((n:ℝ)+1)/Real.sqrt d)
  | .site .out₂ n => -(((n:ℝ)+1)/Real.sqrt d)
def broadArmScale (r : ℝ) : Arm → ℝ
  | .incoming => r
  | .out₁ => 1
  | .out₂ => 1
def broadMoving (b r d v shift t : ℝ) (x : Vertex) :=
  broadProfile b (v*t-shift+broadOffset r d x)

theorem broad_D_constraints {alpha b r d : ℝ} (hD : broadD alpha b r ≤ d) :
    0 < d ∧ r^2 ≤ d ∧ r^4*broadK b*Real.exp (broadM b)/(3*(b-alpha)) ≤ d ∧
      ((broadP b*Real.exp (broadP b)*(r^2+2)/2+alpha/broadm b+broadSpeed alpha b)/(r-2))^2 ≤ d := by
  have h₁ : (1:ℝ) ≤ d := (le_max_left _ _).trans hD
  have h₂ := (le_max_right _ _).trans hD
  have h₃ := (le_max_right _ _).trans h₂
  exact ⟨by linarith,(le_max_left _ _).trans h₂,(le_max_left _ _).trans h₃,
    (le_max_right _ _).trans h₃⟩

theorem ray_swap (a d l u r : ℝ) : ray a d l u r = ray a d r u l := by unfold ray; ring

theorem broad_moving_site_residual (alpha b r d v shift t : ℝ) (j : Arm) (n : ℕ) :
    residual alpha d (broadMoving b r d v shift t) (.site j n) =
      ray alpha d
        (broadProfile b (v*t-shift+broadOffset r d (.site j n)-broadArmScale r j/Real.sqrt d))
        (broadMoving b r d v shift t (.site j n))
        (broadProfile b (v*t-shift+broadOffset r d (.site j n)+broadArmScale r j/Real.sqrt d)) := by
  cases j with
  | incoming =>
    cases n <;> simp only [residual,broadMoving,broadOffset,broadArmScale,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,zero_add,add_zero,mul_one] <;> congr 1 <;> congr 1 <;> ring
  | out₁ =>
    cases n <;> simp only [residual,broadMoving,broadOffset,broadArmScale,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,zero_add,add_zero,mul_one] <;>
      rw [ray_swap] <;> congr 1 <;> congr 1 <;> ring
  | out₂ =>
    cases n <;> simp only [residual,broadMoving,broadOffset,broadArmScale,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one,zero_add,add_zero,mul_one] <;>
      rw [ray_swap] <;> congr 1 <;> congr 1 <;> ring

theorem broad_moving_hasDerivAt {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (r d v shift t : ℝ) (x : Vertex) :
    HasDerivAt (fun u => broadMoving b r d v shift u x)
      (v*broadVelocity b (v*t-shift+broadOffset r d x)) t := by
  convert broad_translated_hasDerivAt hb₀ hbhalf v (broadOffset r d x-shift) t using 1 <;>
    (try funext u) <;> (try dsimp [broadMoving]) <;> congr 1 <;> ring

theorem broad_moving_range {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (r d v shift t : ℝ) (x : Vertex) :
    0 < broadMoving b r d v shift t x ∧ broadMoving b r d v shift t x < 1 := by
  have h := broad_profile_range (s:=v*t-shift+broadOffset r d x) hb₀ hbhalf
  exact ⟨h.1,h.2.1⟩

theorem broad_moving_subsolution {alpha b r d : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (halpha₀ : 0 ≤ alpha) (halpha : alpha < b) (hr : 2 < r) (hrR : r ≤ scaleRatio b)
    (hD : broadD alpha b r ≤ d) (shift : ℝ) (x : Vertex) (t : ℝ) :
    deriv (fun u => broadMoving b r d (broadSpeed alpha b) shift u x) t ≤
      residual alpha d (broadMoving b r d (broadSpeed alpha b) shift t) x := by
  have hc := broad_D_constraints hD
  have hv : 0 ≤ broadSpeed alpha b := by
    unfold broadSpeed
    exact div_nonneg (sub_nonneg.mpr halpha.le) (by have := (broad_constants_pos hb₀ hbhalf).1; positivity)
  rw [(broad_moving_hasDerivAt hb₀ hbhalf r d (broadSpeed alpha b) shift t x).deriv]
  cases x with
  | junction =>
    have hh := broad_hub_square_subsolution (s:=broadSpeed alpha b*t-shift) hb₀ hbhalf
      halpha₀ hc.1 hr hv hc.2.1 hc.2.2.2
    simpa [residual,broadMoving,broadOffset,sub_eq_add_neg] using hh
  | site j n =>
    rw [broad_moving_site_residual]
    have hm := broad_two_ray_margins (s:=broadSpeed alpha b*t-shift+broadOffset r d (.site j n))
      hb₀ hbhalf halpha hc.1 hr hrR hc.2.1 hc.2.2.1
    have hu := broad_profile_range (s:=broadSpeed alpha b*t-shift+broadOffset r d (.site j n)) hb₀ hbhalf
    have hw := weight_nonneg hu.1.le hu.2.1.le
    have hmargin : 0 ≤ (b-alpha)/2*weight (broadProfile b
        (broadSpeed alpha b*t-shift+broadOffset r d (.site j n))) :=
      mul_nonneg (by linarith) hw
    cases j <;> dsimp [broadArmScale,broadMoving,broadSpeed] at * <;> linarith [hm.1,hm.2]

end
end Pinning.Lattice
