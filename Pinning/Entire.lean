module

public import Pinning.Decay
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The entire generating function and its exponential parametrization. -/
@[expose] public section
namespace Pinning.Series
open Filter
open scoped Topology

theorem summable_coeff_mul_pow {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (ha : IsSequence δ a) {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun k : ℕ => a k * R^k) := by
  obtain ⟨C, hC, hb⟩ := superexponential_decay hδ ha ((R + 1) / δ)
  have hm : ∀ k : ℕ, a k * R^k ≤ C * Real.exp (-(k : ℝ)) := by
    intro k
    have heR : R ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
    calc
      a k * R^k ≤ (C * Real.exp (-((R + 1) / δ) * δ * k)) * (Real.exp R)^k :=
        mul_le_mul (hb k) (pow_le_pow_left₀ hR heR k) (by positivity) (by positivity)
      _ = C * Real.exp (-(k : ℝ)) := by
        rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        congr 2
        field_simp
        ring
  exact (Real.summable_exp_neg_nat.mul_left C).of_nonneg_of_le
    (fun k => mul_nonneg (sequence_bounds hδ ha k).1 (pow_nonneg hR k)) hm

noncomputable def generating (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ)^(k - 1) * (a k : ℂ) * z^k

/-- The root limit asserted in Proposition 2.3(i). -/
theorem coefficient_root_tendsto_zero {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (ha : IsSequence δ a) :
    Tendsto (fun k : ℕ => (a k)^((k : ℝ)⁻¹)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall (fun k =>
      hb.trans_le (Real.rpow_nonneg (sequence_bounds hδ ha k).1 _))
  · intro ε hε
    have hs := summable_coeff_mul_pow hδ ha (inv_nonneg.mpr hε.le)
    have he := (tendsto_order.mp hs.tendsto_atTop_zero).2 1 (by norm_num)
    filter_upwards [he, eventually_ge_atTop 1] with k hk hk1
    have hkn : k ≠ 0 := by omega
    have hid : (ε⁻¹)^k * ε^k = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hε), one_pow]
    have hp : a k < ε^k := by
      calc
        a k = (a k * (ε⁻¹)^k) * ε^k := by rw [mul_assoc, hid, mul_one]
        _ < 1 * ε^k := mul_lt_mul_of_pos_right hk (pow_pos hε _)
        _ = _ := one_mul _
    have hr := Real.rpow_lt_rpow (sequence_bounds hδ ha k).1 hp
      (inv_pos.mpr (show 0 < (k : ℝ) by exact_mod_cast (show 0 < k by omega)))
    simpa only [Real.pow_rpow_inv_natCast hε.le hkn] using hr

lemma norm_generating_term {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (ha : IsSequence δ a) (k : ℕ) (z : ℂ) :
    ‖(-1 : ℂ)^(k - 1) * (a k : ℂ) * z^k‖ = a k * ‖z‖^k := by
  simp [norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (sequence_bounds hδ ha k).1]

theorem generating_hasSum {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (ha : IsSequence δ a) (z : ℂ) :
    HasSum (fun k : ℕ => (-1 : ℂ)^(k - 1) * (a k : ℂ) * z^k) (generating a z) := by
  apply Summable.hasSum
  apply Summable.of_norm
  simpa only [norm_generating_term hδ ha] using
    summable_coeff_mul_pow hδ ha (norm_nonneg z)

/-- The generating function in Proposition 2.3(i), proved entire from Lemma 3.2. -/
theorem generating_entire {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (ha : IsSequence δ a) : Differentiable ℂ (generating a) := by
  intro z
  let R := ‖z‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hs := summable_coeff_mul_pow hδ ha hR
  have hd : DifferentiableOn ℂ (generating a) (Metric.ball 0 R) := by
    apply Complex.differentiableOn_tsum_of_summable_norm hs
    · intro k
      exact ((differentiable_const _).mul (differentiable_id.pow k)).differentiableOn
    · exact Metric.isOpen_ball
    · intro k w hw
      rw [norm_generating_term hδ ha]
      apply mul_le_mul_of_nonneg_left _ (sequence_bounds hδ ha k).1
      apply pow_le_pow_left₀ (norm_nonneg w)
      exact (by simpa [Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < R).le
  apply hd.differentiableAt (Metric.isOpen_ball.mem_nhds _)
  simp [R, Metric.mem_ball, dist_zero_right]

noncomputable def front (a : ℕ → ℝ) (lam : ℝ) (z : ℂ) : ℂ :=
  generating a (Complex.exp (-(lam : ℂ) * z))

theorem front_entire {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (ha : IsSequence δ a) (lam : ℝ) : Differentiable ℂ (front a lam) := by
  apply (generating_entire hδ ha).comp
  fun_prop

theorem front_periodic (a : ℕ → ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    Function.Periodic (front a lam) (2 * Real.pi * Complex.I / (lam : ℂ)) := by
  intro z
  have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
  have heq : -(lam : ℂ) * (z + 2 * Real.pi * Complex.I / (lam : ℂ)) =
      -(lam : ℂ) * z - 2 * Real.pi * Complex.I := by field_simp; ring
  simp [front, heq, Complex.exp_sub]

end Pinning.Series
