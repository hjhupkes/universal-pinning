import Pinning.Basic
import Mathlib.Analysis.Complex.Exponential

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- The actual degree-32 exponential remainder used by the JavaScript verifier. -/
theorem exponential_series32 {z : ℝ} (hz₀ : 0≤z) (hz₁ : z≤1/8) :
    0≤Real.exp z-(∑ m ∈ Finset.range 33, z^m/(m.factorial:ℝ)) ∧
    Real.exp z-(∑ m ∈ Finset.range 33, z^m/(m.factorial:ℝ)) ≤
      (8/7)*z^33/(Nat.factorial 33:ℝ) := by
  have hlow := Real.sum_le_exp_of_nonneg hz₀ 33
  have hupp := Real.exp_bound' hz₀ (show z≤1 by linarith) (show 0<(33:ℕ) by omega)
  have hcoef : (34:ℝ)/((Nat.factorial 33:ℝ)*33)≤(8/7)/(Nat.factorial 33:ℝ) := by norm_num
  have hterm := mul_le_mul_of_nonneg_left hcoef (pow_nonneg hz₀ 33)
  refine ⟨by linarith, ?_⟩
  calc
    _ ≤ z^33*34/((Nat.factorial 33:ℝ)*33) := by linarith
    _ = z^33*(34/((Nat.factorial 33:ℝ)*33)) := by ring
    _ ≤ z^33*((8/7)/(Nat.factorial 33:ℝ)) := hterm
    _ = (8/7)*z^33/(Nat.factorial 33:ℝ) := by ring

theorem taylor_term_recursion (z : ℝ) (n : ℕ) :
    z^(n+1)/(Nat.factorial (n+1):ℝ) =
      (z^n/(Nat.factorial n:ℝ))*z/(n+1) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hf : (Nat.factorial n:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn : (n:ℝ)+1≠0 := by positivity
  field_simp [hf, hn] <;> ring

theorem exponential_squaring {x lo hi : ℝ} (hlo₀ : 0≤lo)
    (hlo : lo≤Real.exp x) (hhi : Real.exp x≤hi) :
    lo^2≤Real.exp (2*x) ∧ Real.exp (2*x)≤hi^2 := by
  have heq : Real.exp (2*x)=(Real.exp x)^2 := by rw [two_mul, Real.exp_add]; ring
  rw [heq]
  have hexp := Real.exp_pos x
  have hhi₀ : 0≤hi := hexp.le.trans hhi
  constructor <;> nlinarith

theorem exponential_negative_reciprocal (x : ℝ) : Real.exp (-x)=1/Real.exp x := by
  rw [Real.exp_neg, one_div]

theorem sqrt_interval_sound {x lo hi : ℝ} (hx : 0≤x) (hlo : 0≤lo) (hhi : 0≤hi)
    (hlo₂ : lo^2≤x) (hhi₂ : x≤hi^2) : lo≤Real.sqrt x ∧ Real.sqrt x≤hi := by
  have hs₀ := Real.sqrt_nonneg x
  have hs₂ := Real.sq_sqrt hx
  constructor <;> nlinarith

end
end Pinning.Lattice
