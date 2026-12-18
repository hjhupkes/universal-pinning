import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace Pinning.Lattice

def f (a u : ℝ) : ℝ := u * (1 - u) * (u - a)

def weight (u : ℝ) : ℝ := u * (1 - u)

def potential (a u : ℝ) : ℝ := -u ^ 4 / 4 + (1 + a) * u ^ 3 / 3 - a * u ^ 2 / 2

def f' (a u : ℝ) : ℝ := -3 * u ^ 2 + 2 * (1 + a) * u - a

def stationaryResidual (a d left u right : ℝ) : ℝ := d * (left - 2 * u + right) + f a u

theorem reflection (a u : ℝ) : f a (1 - u) = -f (1 - a) u := by
  unfold f
  ring

theorem weight_pos {u : ℝ} (h₀ : 0 < u) (h₁ : u < 1) : 0 < weight u :=
  mul_pos h₀ (sub_pos.mpr h₁)

theorem residual_reflection (a d l u r : ℝ) :
    stationaryResidual a d (1-l) (1-u) (1-r) = -stationaryResidual (1-a) d l u r := by
  unfold stationaryResidual
  rw [reflection]
  ring

theorem derivative_potential (a u : ℝ) : HasDerivAt (potential a) (f a u) u := by
  convert ((((hasDerivAt_id u).pow 4).neg.div_const 4).add
    (((hasDerivAt_id u).pow 3).const_mul (1+a) |>.div_const 3)).sub
    (((hasDerivAt_id u).pow 2).const_mul a |>.div_const 2) using 1 <;>
    (try funext x) <;> (try dsimp [potential, f, id]) <;> ring

/-- A nonnegative concave sequence on the natural numbers is monotone. -/
theorem concave_nat_sequence_monotone {v : ℕ → ℝ}
    (hv : ∀ n, 0 ≤ v n)
    (hc : ∀ n, v (n+2)-v (n+1) ≤ v (n+1)-v n) : Monotone v := by
  have hinc : Antitone (fun n => v (n+1)-v n) :=
    antitone_nat_of_succ_le hc
  apply monotone_nat_of_le_succ
  intro n
  by_contra h
  have hd : 0 < v n-v (n+1) := sub_pos.mpr (lt_of_not_ge h)
  have hlin : ∀ m : ℕ, v (n+m) ≤ v n+(m:ℝ)*(v (n+1)-v n) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hs := hinc (show n ≤ n+m by omega)
      simp only [Nat.cast_add,Nat.cast_one]
      rw [show n+(m+1)=n+m+1 by omega]
      dsimp only at hs
      nlinarith
  obtain ⟨m,hm⟩ := exists_nat_gt (v n/(v n-v (n+1)))
  have hmul : v n < (m:ℝ)*(v n-v (n+1)) := (div_lt_iff₀ hd).mp hm
  have hlo := hv (n+m)
  have hhi := hlin m
  nlinarith

def lineResidual (a d : ℝ) (U : ℤ → ℝ) (k : ℤ) : ℝ :=
  stationaryResidual a d (U (k-1)) (U k) (U (k+1))

def coordinateEnergy (beta d left right s : ℝ) : ℝ :=
  d/2*((s-left)^2+(right-s)^2)-potential beta s

theorem coordinateEnergy_derivative (beta d left right s : ℝ) :
    HasDerivAt (coordinateEnergy beta d left right) (-stationaryResidual beta d left s right) s := by
  convert (((((hasDerivAt_id s).sub_const left).pow 2).add
    (((hasDerivAt_const s right).sub (hasDerivAt_id s)).pow 2)).const_mul (d/2)).sub
      (derivative_potential beta s) using 1 <;>
    (try funext x) <;> (try dsimp [coordinateEnergy, stationaryResidual, id]) <;> ring

end Pinning.Lattice
