module

public import Pinning.FunctionalEquation

/-! Reflection symmetry on the lattice, and elementary analytic gap properties. -/
@[expose] public section
namespace Pinning.Series

lemma nagumo_reflection (w : ℂ) : nagumo (1 - w) = -nagumo w := by
  unfold nagumo
  ring

/-- The algebraic reflection argument in the proof of Proposition 2.5. -/
theorem lattice_reflection (u : ℤ → ℂ) (H : ℂ)
    (hu : ∀ j : ℤ, u (j + 1) + u (j - 1) - 2 * u j + H * nagumo (u j) = 0)
    (hmid : u 0 = 1 / 2) (j : ℤ) : u j + u (-j) = 1 := by
  have hn : ∀ n : ℕ, u (n : ℤ) + u (-(n : ℤ)) = 1 := by
    apply Nat.twoStepInduction
    · norm_num [hmid]
    · have h := hu 0
      simp only [zero_add, zero_sub, hmid] at h
      norm_num [nagumo] at h
      linear_combination h
    · intro n hn hn1
      have hp := hu ((n : ℤ) + 1)
      have hm := hu (-((n : ℤ) + 1))
      have hr : u (-((n : ℤ) + 1)) = 1 - u ((n : ℤ) + 1) := by
        push_cast at hn1
        linear_combination hn1
      have hnr : u (-(n : ℤ)) = 1 - u (n : ℤ) := by linear_combination hn
      rw [hr, nagumo_reflection] at hm
      have hid1 : (n : ℤ) + 1 - 1 = n := by ring
      have hid2 : -((n : ℤ) + 1) + 1 = -(n : ℤ) := by ring
      have hid3 : -((n : ℤ) + 1) - 1 = -((n : ℤ) + 2) := by ring
      rw [hid1] at hp
      rw [show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring] at hp
      rw [hid2, hid3, hnr] at hm
      push_cast
      linear_combination hp + hm
  cases j with
  | ofNat n => exact hn n
  | negSucc n =>
    have h := hn (n + 1)
    simpa only [Int.negSucc_eq, Int.natCast_add, Int.natCast_one, neg_neg, add_comm] using h

noncomputable def gap (u : ℂ → ℂ) (zstar ξ : ℂ) : ℂ :=
  u (zstar + ξ) + u (zstar - ξ) - 1

theorem gap_entire {u : ℂ → ℂ} (hu : Differentiable ℂ u) (zstar : ℂ) :
    Differentiable ℂ (gap u zstar) := by
  unfold gap
  fun_prop

theorem gap_even (u : ℂ → ℂ) (zstar ξ : ℂ) : gap u zstar (-ξ) = gap u zstar ξ := by
  simp [gap, sub_eq_add_neg, add_comm]

theorem gap_zero_on_lattice {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ} (ha : IsSequence δ a)
    {lam h : ℝ} (hparam : lam * h = δ) (hstep : h ^ 2 = 4 * (Real.cosh δ - 1))
    (zstar : ℂ) (hmid : front a lam zstar = 1 / 2) (j : ℤ) :
    gap (front a lam) zstar ((j : ℂ) * h) = 0 := by
  let u : ℤ → ℂ := fun k => front a lam (zstar + (k : ℂ) * h)
  have hu : ∀ k : ℤ, u (k + 1) + u (k - 1) - 2 * u k +
      (h : ℂ)^2 * nagumo (u k) = 0 := by
    intro k
    have heqp : zstar + ((k + 1 : ℤ) : ℂ) * h = (zstar + (k : ℂ) * h) + h := by
      push_cast; ring
    have heqm : zstar + ((k - 1 : ℤ) : ℂ) * h = (zstar + (k : ℂ) * h) - h := by
      push_cast; ring
    simpa only [u, heqp, heqm] using front_nagumo hδ ha hparam hstep (zstar + (k : ℂ) * h)
  have hm : u 0 = 1 / 2 := by simpa [u] using hmid
  have hr := lattice_reflection u ((h : ℂ)^2) hu hm j
  simp only [u, Int.cast_neg, neg_mul, ← sub_eq_add_neg] at hr
  unfold gap
  linear_combination hr

theorem gap_hasDerivAt {u : ℂ → ℂ} (hu : Differentiable ℂ u) (zstar ξ : ℂ) :
    HasDerivAt (gap u zstar) (deriv u (zstar + ξ) - deriv u (zstar - ξ)) ξ := by
  unfold gap
  have hp := (hu (zstar + ξ)).hasDerivAt.comp ξ ((hasDerivAt_id ξ).const_add zstar)
  have hm := (hu (zstar - ξ)).hasDerivAt.comp ξ ((hasDerivAt_id ξ).const_sub zstar)
  simpa only [Function.comp_def, Pi.add_apply, mul_one, mul_neg_one, sub_eq_add_neg] using
    (hp.add hm).sub_const 1

end Pinning.Series
