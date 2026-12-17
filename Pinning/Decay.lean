module

public import Pinning.Sequence
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Superexponential decay (Lemma 3.2), derived from the positive recursion. -/
@[expose] public section
namespace Pinning.Series
open Finset

noncomputable def weighted (a : ℕ → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  Real.exp (t * k) * a k

lemma pair_weighted (a : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    pair (weighted a t) k = Real.exp (t * k) * pair a k := by
  simp only [pair, weighted, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have hs : j + 1 + (k - 1 - j) = k := by omega
  have he : Real.exp (t * (j + 1)) * Real.exp (t * (k - 1 - j : ℕ)) =
      Real.exp (t * k) := by
    rw [← Real.exp_add, ← mul_add]
    norm_cast
    rw [hs]
  calc
    _ = (Real.exp (t * (j + 1)) * Real.exp (t * (k - 1 - j : ℕ))) *
        (a (j + 1) * a (k - 1 - j)) := by push_cast; ring
    _ = _ := by rw [he]

lemma triple_weighted (a : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    triple (weighted a t) k = Real.exp (t * k) * triple a k := by
  simp only [triple, weighted, pair_weighted, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have hs : j + 1 + (k - 1 - j) = k := by omega
  have he : Real.exp (t * (j + 1)) * Real.exp (t * (k - 1 - j : ℕ)) =
      Real.exp (t * k) := by
    rw [← Real.exp_add, ← mul_add]
    norm_cast
    rw [hs]
  calc
    _ = (Real.exp (t * (j + 1)) * Real.exp (t * (k - 1 - j : ℕ))) *
        (a (j + 1) * pair a (k - 1 - j)) := by push_cast; ring
    _ = _ := by rw [he]

lemma weighted_recurrence {δ : ℝ} {a : ℕ → ℝ} (ha : IsSequence δ a)
    (t : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    multiplier δ k * weighted a t k =
      triple (weighted a t) k + 3 / 2 * pair (weighted a t) k := by
  rw [triple_weighted, pair_weighted, weighted]
  linear_combination Real.exp (t * k) * ha.recurrence k hk

lemma weighted_improvement {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (ha : IsSequence δ a) (t : ℝ) {M : ℝ} (hM : 1 ≤ M)
    (hb : ∀ k, weighted a t k ≤ M) :
    ∃ M' : ℝ, 1 ≤ M' ∧ ∀ k, weighted a (t + δ / 2) k ≤ M' := by
  obtain ⟨D, hD, hDb⟩ := exists_multiplier_exp_bound δ hδ
  let B := 16 * D * M^3 / δ^2
  refine ⟨max 1 (max B (Real.exp (t + δ / 2))), le_max_left _ _, ?_⟩
  intro k
  rcases k with _ | _ | n
  · simp [weighted, ha.zero]
  · simp [weighted, ha.one]
  · have hpos := multiplier_pos δ hδ (k := n + 2) (by omega)
    have hw : ∀ j, 0 ≤ weighted a t j := fun j =>
      mul_nonneg (Real.exp_pos _).le (sequence_bounds hδ ha j).1
    have hp := pair_le_const (show 0 ≤ M by linarith) (k := n + 2)
      (fun j _ => ⟨hw j, hb j⟩)
    have ht := triple_le_const (show 0 ≤ M by linarith) (n := n)
      (fun j _ => ⟨hw j, hb j⟩)
    have hr := weighted_recurrence ha t (k := n + 2) (by omega)
    have hd := hDb (n + 2) (by omega)
    have hM2 : M^2 ≤ M^3 := by
      nlinarith only [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hM)]
    have hconv : multiplier δ (n + 2) * weighted a t (n + 2) ≤
        2 * (n + 2 : ℝ)^2 * M^3 := by
      rw [show n + 2 - 1 = n + 1 by omega, Nat.cast_add_one] at hp
      have hpm := mul_le_mul_of_nonneg_left hM2 (show 0 ≤ (n : ℝ) + 1 by positivity)
      nlinarith only [hp, ht, hr, hpm, show 0 ≤ M^3 by positivity,
        mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (show 0 ≤ M^3 by positivity)]
    have hex : (n + 2 : ℝ)^2 ≤ 8 / δ^2 * Real.exp (δ / 2 * (n + 2 : ℝ)) := by
      have he := Real.pow_div_factorial_le_exp (δ / 2 * (n + 2 : ℝ))
        (show 0 ≤ δ / 2 * (n + 2 : ℝ) by positivity) 2
      norm_num at he
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
      nlinarith only [he]
    have hid : weighted a (t + δ / 2) (n + 2) =
        Real.exp (δ * (n + 2 : ℝ)) * weighted a t (n + 2) /
          Real.exp (δ / 2 * (n + 2 : ℝ)) := by
      simp only [weighted]
      have heq : Real.exp ((t + δ / 2) * (n + 2 : ℝ)) =
          Real.exp (δ * (n + 2 : ℝ)) * Real.exp (t * (n + 2 : ℝ)) /
            Real.exp (δ / 2 * (n + 2 : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_sub]
        congr 1
        ring
      push_cast
      rw [heq]
      ring
    have hew := mul_le_mul_of_nonneg_right hd (hw (n + 2))
    have hdc := mul_le_mul_of_nonneg_left hconv hD.le
    have hpoly := mul_le_mul_of_nonneg_left hex (show 0 ≤ 2 * D * M^3 by positivity)
    have hfinal : weighted a (t + δ / 2) (n + 2) ≤ B := by
      rw [hid, div_le_iff₀ (Real.exp_pos _)]
      dsimp [B]
      push_cast at hew
      calc
        _ ≤ D * (multiplier δ (n + 2) * weighted a t (n + 2)) := by
          convert hew using 1 <;> ring
        _ ≤ D * (2 * (n + 2 : ℝ)^2 * M^3) := hdc
        _ ≤ _ := by convert hpoly using 1 <;> ring
    exact hfinal.trans ((le_max_left _ _).trans (le_max_right _ _))

/-- Lemma 3.2 (`lem:superexp`), also valid for nonpositive ρ. -/
theorem superexponential_decay {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (ha : IsSequence δ a) (ρ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, a k ≤ C * Real.exp (-ρ * δ * k) := by
  have rates : ∀ n : ℕ, ∃ M : ℝ, 1 ≤ M ∧
      ∀ k, weighted a ((n : ℝ) * δ / 2) k ≤ M := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, le_rfl, ?_⟩
      intro k
      simpa [weighted] using (sequence_bounds hδ ha k).2
    | succ n ih =>
      obtain ⟨M, hM, hb⟩ := ih
      obtain ⟨M', hM', hb'⟩ := weighted_improvement hδ ha _ hM hb
      refine ⟨M', hM', ?_⟩
      have heq : ((n + 1 : ℕ) : ℝ) * δ / 2 = (n : ℝ) * δ / 2 + δ / 2 := by
        push_cast
        ring
      simpa only [heq] using hb'
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * ρ)
  obtain ⟨M, hM, hb⟩ := rates n
  refine ⟨M, by linarith, ?_⟩
  intro k
  have hrate : ρ * δ ≤ (n : ℝ) * δ / 2 := by nlinarith only [hn, hδ]
  have he : Real.exp (ρ * δ * k) ≤ Real.exp ((n : ℝ) * δ / 2 * k) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg k))
  have hb' : Real.exp (ρ * δ * k) * a k ≤ M :=
    (mul_le_mul_of_nonneg_right he (sequence_bounds hδ ha k).1).trans (hb k)
  have hepos := Real.exp_pos (ρ * δ * k)
  have hdiv : a k ≤ M / Real.exp (ρ * δ * k) :=
    (le_div_iff₀ hepos).mpr (by simpa [mul_comm] using hb')
  simpa [div_eq_mul_inv, ← Real.exp_neg, neg_mul] using hdiv

end Pinning.Series
