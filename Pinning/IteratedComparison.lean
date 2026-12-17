import Pinning.Cooperative
import Mathlib.Topology.Algebra.Order.Floor

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def seriesBound (C M : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (C*M^n/(Nat.factorial n:ℝ))*t^n

theorem seriesBound_derivative (C M : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (seriesBound C M (n+1)) (M*seriesBound C M n t) t := by
  convert ((hasDerivAt_id t).pow (n+1)).const_mul
    (C*M^(n+1)/(Nat.factorial (n+1):ℝ)) using 1
  · funext s; rfl
  · dsimp only [seriesBound, id]
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hn : (Nat.factorial n:ℝ)≠0 := by positivity
    have hn₁ : ((n+1:ℕ):ℝ)≠0 := by positivity
    field_simp

theorem seriesBound_tendsto (C M t : ℝ) :
    Filter.Tendsto (fun n => seriesBound C M n t) Filter.atTop (nhds 0) := by
  have h := (FloorSemiring.tendsto_pow_div_factorial_atTop (M*t)).const_mul C
  convert h using 1
  · funext n
    simp only [seriesBound, mul_pow]
    ring
  · simp

/-- Iterated scalar integration with uniform bounds over an arbitrary index set.
    This proves order without assuming a spatial supremum is attained or differentiable. -/
theorem iterated_comparison_zero {ι : Type*} {z dz : ℝ → ι → ℝ} {C M T : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hcont : ∀ x, ContinuousOn (fun t => z t x) (Set.Icc 0 T))
    (hderiv : ∀ x t, t ∈ Set.Ioo 0 T → HasDerivAt (fun s => z s x) (dz t x) t)
    (hinitial : ∀ x, z 0 x ≤ 0)
    (hbound : ∀ x t, t ∈ Set.Icc 0 T → z t x ≤ C)
    (hstep : ∀ B : ℝ → ℝ, (∀ t ∈ Set.Icc 0 T, 0 ≤ B t) →
      (∀ x t, t ∈ Set.Icc 0 T → z t x ≤ B t) →
      ∀ x t, t ∈ Set.Ioo 0 T → dz t x ≤ M*B t) :
    ∀ x t, t ∈ Set.Icc 0 T → z t x ≤ 0 := by
  have hiter : ∀ n x t, t ∈ Set.Icc 0 T → z t x ≤ seriesBound C M n t := by
    intro n
    induction n with
    | zero => simpa [seriesBound] using hbound
    | succ n ih =>
      have hp : ∀ t ∈ Set.Icc 0 T, 0 ≤ seriesBound C M n t := by
        intro t ht
        exact mul_nonneg (div_nonneg (mul_nonneg hC (pow_nonneg hM n)) (by positivity))
          (pow_nonneg ht.1 n)
      have hdz := hstep (seriesBound C M n) hp ih
      intro x t ht
      have hanti : AntitoneOn (fun s => z s x-seriesBound C M (n+1) s) (Set.Icc 0 T) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0:ℝ) T)
          ((hcont x).sub (fun s _ => (seriesBound_derivative C M n s).continuousAt.continuousWithinAt))
          (f' := fun s => dz s x-M*seriesBound C M n s)
        · intro s hs
          rw [interior_Icc] at hs
          exact ((hderiv x s hs).sub (seriesBound_derivative C M n s)).hasDerivWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          exact sub_nonpos.mpr (hdz x s hs)
      have hi := hanti (show (0:ℝ) ∈ Set.Icc 0 T from ⟨le_rfl,hT⟩) ht ht.1
      change z t x-seriesBound C M (n+1) t ≤ z 0 x-seriesBound C M (n+1) 0 at hi
      have hz : seriesBound C M (n+1) 0=0 := by simp [seriesBound]
      rw [hz, sub_zero] at hi
      linarith [hinitial x]
  intro x t ht
  exact ge_of_tendsto (seriesBound_tendsto C M t)
    (Filter.Eventually.of_forall (fun n => hiter n x t ht))

end
end Pinning.Lattice
