import Pinning.Basic

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

inductive Arm where | incoming | out₁ | out₂
  deriving DecidableEq
inductive Vertex where | junction | site (arm : Arm) (index : ℕ)
  deriving DecidableEq

/-- Index zero is manuscript ray site n=1. Every junction has one reaction. -/
def residual (a d : ℝ) (U : Vertex → ℝ) : Vertex → ℝ
  | .junction => hub a d (U (.site .incoming 0)) (U (.site .out₁ 0))
      (U (.site .out₂ 0)) (U .junction)
  | .site j 0 => ray a d (U .junction) (U (.site j 0)) (U (.site j 1))
  | .site j (n+1) => ray a d (U (.site j n)) (U (.site j (n+1))) (U (.site j (n+2)))

def starProfile (z : ℝ) (i o : ℕ → ℝ) : Vertex → ℝ
  | .junction => z
  | .site .incoming n => i n
  | .site .out₁ n => o n
  | .site .out₂ n => o n

def IsSupersolution (a d : ℝ) (U : Vertex → ℝ) : Prop :=
  ∀ x, residual a d U x ≤ 0

def IsConnectionBarrier (a d : ℝ) (U : Vertex → ℝ) : Prop :=
  IsSupersolution a d U ∧ (∀ x, 0 ≤ U x ∧ U x ≤ 1) ∧
  Filter.Tendsto (fun n => U (.site .incoming n)) Filter.atTop (nhds 1) ∧
  Filter.Tendsto (fun n => U (.site .out₁ n)) Filter.atTop (nhds 0) ∧
  Filter.Tendsto (fun n => U (.site .out₂ n)) Filter.atTop (nhds 0)

theorem residual_reflection (a d : ℝ) (U : Vertex → ℝ) (x : Vertex) :
    residual a d (fun y => 1-U y) x = -residual (1-a) d U x := by
  cases x with
  | junction => exact hub_reflection _ _ _ _ _ _
  | site j n => cases n <;> exact ray_reflection _ _ _ _ _

theorem star_supersolution {a d z : ℝ} {i o : ℕ → ℝ}
    (hh : hub a d (i 0) (o 0) (o 0) z ≤ 0)
    (hi₀ : ray a d z (i 0) (i 1) ≤ 0)
    (ho₀ : ray a d z (o 0) (o 1) ≤ 0)
    (hi : ∀ n, ray a d (i n) (i (n+1)) (i (n+2)) ≤ 0)
    (ho : ∀ n, ray a d (o n) (o (n+1)) (o (n+2)) ≤ 0) :
    IsSupersolution a d (starProfile z i o) := by
  intro x
  cases x with
  | junction => exact hh
  | site j n =>
    cases j <;> cases n with
    | zero => assumption
    | succ n => first | exact hi n | exact ho n

theorem star_range {z : ℝ} {i o : ℕ → ℝ} (hz : 0 ≤ z ∧ z ≤ 1)
    (hi : ∀ n, 0 ≤ i n ∧ i n ≤ 1) (ho : ∀ n, 0 ≤ o n ∧ o n ≤ 1) :
    ∀ x, 0 ≤ starProfile z i o x ∧ starProfile z i o x ≤ 1 := by
  intro x
  cases x with
  | junction => exact hz
  | site j n => cases j <;> first | exact hi n | exact ho n

theorem residual_detuning (a b d : ℝ) (U : Vertex → ℝ) (x : Vertex) :
    residual a d U x = residual b d U x + (b-a)*weight (U x) := by
  cases x with
  | junction => simp only [residual, hub, detuning a b]; ring
  | site j n => cases n <;> simp only [residual, ray, detuning a b] <;> ring

theorem supersolution_larger_detuning {a b d : ℝ} {U : Vertex → ℝ}
    (hab : a ≤ b) (hU : IsSupersolution a d U) (hrange : ∀ x, 0 ≤ U x ∧ U x ≤ 1) :
    IsSupersolution b d U := by
  intro x
  rw [residual_detuning b a]
  have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab)
    (weight_nonneg (hrange x).1 (hrange x).2)
  linarith [hU x]

end
end Pinning.Lattice
