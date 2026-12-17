import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Pinning.Lattice

noncomputable section

def f (a u : ℝ) : ℝ := u * (1 - u) * (u - a)
def weight (u : ℝ) : ℝ := u * (1 - u)
def potential (a u : ℝ) : ℝ := -u ^ 4 / 4 + (1 + a) * u ^ 3 / 3 - a * u ^ 2 / 2
def f' (a u : ℝ) : ℝ := -3 * u ^ 2 + 2 * (1 + a) * u - a
def f'' (a u : ℝ) : ℝ := -6 * u + 2 * (1 + a)
def ray (a d left u right : ℝ) : ℝ := d * (left - 2 * u + right) + f a u
def hub (a d incoming out₁ out₂ u : ℝ) : ℝ :=
  d * (incoming + out₁ + out₂ - 3 * u) + f a u

theorem reflection (a u : ℝ) : f a (1 - u) = -f (1 - a) u := by
  unfold f
  ring

theorem detuning (a b u : ℝ) : f a u = f b u + (b - a) * weight u := by
  unfold f weight
  ring

theorem weight_nonneg {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) : 0 ≤ weight u :=
  mul_nonneg h₀ (sub_nonneg.mpr h₁)

theorem weight_pos {u : ℝ} (h₀ : 0 < u) (h₁ : u < 1) : 0 < weight u :=
  mul_pos h₀ (sub_pos.mpr h₁)

theorem f_pos {a u : ℝ} (h₀ : 0 < u) (h₁ : u < 1) (ha : a < u) : 0 < f a u :=
  mul_pos (weight_pos h₀ h₁) (sub_pos.mpr ha)

theorem reaction_antitone {a b u : ℝ} (hab : a ≤ b) (h₀ : 0 ≤ u)
    (h₁ : u ≤ 1) : f b u ≤ f a u := by
  rw [detuning b a u]
  have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) (weight_nonneg h₀ h₁)
  linarith

theorem ray_reflection (a d l u r : ℝ) :
    ray a d (1-l) (1-u) (1-r) = -ray (1-a) d l u r := by
  unfold ray
  rw [reflection]
  ring

theorem hub_reflection (a d i o₁ o₂ u : ℝ) :
    hub a d (1-i) (1-o₁) (1-o₂) (1-u) = -hub (1-a) d i o₁ o₂ u := by
  unfold hub
  rw [reflection]
  ring

theorem derivative_f (a u : ℝ) : HasDerivAt (f a) (f' a u) u := by
  convert ((hasDerivAt_id u).mul ((hasDerivAt_const u (1 : ℝ)).sub
    (hasDerivAt_id u))).mul ((hasDerivAt_id u).sub (hasDerivAt_const u a)) using 1 <;>
    (try funext x) <;> (try dsimp [f, f', id]) <;> ring

theorem derivative_f' (a u : ℝ) : HasDerivAt (f' a) (f'' a u) u := by
  convert (((hasDerivAt_id u).pow 2).const_mul (-3)).add
    ((hasDerivAt_id u).const_mul (2 * (1+a))) |>.sub (hasDerivAt_const u a) using 1 <;>
    (try funext x) <;> (try dsimp [f', f'', id]) <;> ring

theorem derivative_potential (a u : ℝ) : HasDerivAt (potential a) (f a u) u := by
  convert ((((hasDerivAt_id u).pow 4).neg.div_const 4).add
    (((hasDerivAt_id u).pow 3).const_mul (1+a) |>.div_const 3)).sub
    (((hasDerivAt_id u).pow 2).const_mul a |>.div_const 2) using 1 <;>
    (try funext x) <;> (try dsimp [potential, f, id]) <;> ring

theorem derivative_bounds {a u : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) : |f' a u| ≤ 1 ∧ |f'' a u| ≤ 4 := by
  have hlow : -1 ≤ f' a u := by
    have h₁ := mul_nonneg (sub_nonneg.mpr hu₁) (sub_nonneg.mpr ha₁)
    have h₂ := mul_nonneg hu₀ ha₀
    have h₃ := mul_nonneg hu₀ (sub_nonneg.mpr hu₁)
    dsimp [f']
    nlinarith
  have hupp : f' a u ≤ 1 := by
    by_cases h : u ≤ 1/2
    · have := mul_nonneg ha₀ (show 0 ≤ 1-2*u by linarith)
      dsimp [f']
      nlinarith [sq_nonneg (3*u-1)]
    · have := mul_nonneg (sub_nonneg.mpr ha₁) (show 0 ≤ 2*u-1 by linarith)
      dsimp [f']
      nlinarith [sq_nonneg (3*u-2)]
  constructor
  · exact abs_le.mpr ⟨hlow, hupp⟩
  · rw [abs_le]
    dsimp [f'']
    constructor <;> linarith

theorem reaction_bound {a u : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) : |f a u| ≤ weight u := by
  have hw := weight_nonneg hu₀ hu₁
  have h₁ := mul_nonneg hw (show 0 ≤ 1-u+a by linarith)
  have h₂ := mul_nonneg hw (show 0 ≤ 1+u-a by linarith)
  rw [abs_le]
  dsimp [f, weight] at *
  constructor <;> nlinarith

theorem hub_merge_advantage {a d hi lo u : ℝ} (hd : 0 ≤ d) (h : lo ≤ hi) :
    hub a d hi lo lo u ≤ hub a d hi hi lo u := by
  unfold hub
  nlinarith [mul_nonneg hd (sub_nonneg.mpr h)]

end
end Pinning.Lattice
