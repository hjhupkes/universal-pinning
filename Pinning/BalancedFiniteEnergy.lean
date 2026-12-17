import Pinning.LatticeHilbertQuadratic

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem balanced_finite_action_well_summable {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hsum : Summable (balancedActionTerm d s)) : Summable (fun k => balancedWell (s k)) := by
  apply Summable.of_nonneg_of_le (fun k => balanced_well_nonneg _) _ hsum
  intro k
  have h : 0 ≤ d/2*(s (k+1)-s k)^2 := by positivity
  dsimp [balancedActionTerm]
  linarith

theorem balanced_finite_action_difference_summable {d : ℝ} (hd : 0 < d) {s : ℤ → ℝ}
    (hsum : Summable (balancedActionTerm d s)) : Summable (fun k => (s (k+1)-s k)^2) := by
  have hs := hsum.sub (balanced_finite_action_well_summable hd.le hsum)
  have he : (fun k => balancedActionTerm d s k-balancedWell (s k))=
      (fun k => (d/2)*(s (k+1)-s k)^2) := by funext k; dsimp [balancedActionTerm]; ring
  rw [he] at hs
  have hh := hs.mul_left (2/d)
  convert hh using 1
  funext k
  field_simp

theorem cubic_reaction_square_well_bound {b r : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) : (f b r)^2 ≤ 4*balancedWell r := by
  have hs : (r-b)^2 ≤ 1 := by
    have hlow : -1 ≤ r-b := by linarith
    have hupp : r-b ≤ 1 := by linarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-(r-b)) (by linarith : 0 ≤ 1+(r-b))]
  have h := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (sq_nonneg r) (sq_nonneg (1-r)))
  dsimp [f,balancedWell]
  nlinarith

/-- The linear coefficients in the relative action are in l2 already
    by finite action. No exponential-tail theorem is required. -/
theorem balanced_relative_linear_coefficients {d b : ℝ} (hd : 0 < d)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s)) :
    Memℓp (fun k => s (k+1)-s k) 2 ∧ Memℓp (fun k => f b (s k)) 2 := by
  constructor
  · apply memℓp_gen
    simpa [Real.norm_eq_abs,Real.rpow_two,ENNReal.toReal_ofNat] using
      balanced_finite_action_difference_summable hd hsum
  · have hsumf : Summable (fun k => (f b (s k))^2) :=
      Summable.of_nonneg_of_le (fun k => sq_nonneg _)
        (fun k => cubic_reaction_square_well_bound hb hb1 (hs k).1 (hs k).2)
        ((balanced_finite_action_well_summable hd.le hsum).mul_left 4)
    apply memℓp_gen
    simpa [Real.norm_eq_abs,Real.rpow_two,ENNReal.toReal_ofNat] using hsumf

/-- The full linearization lemma, importing precisely the range, finite
    action and affine minimum already proved for the balanced front. -/
theorem balanced_minimizer_linearization {d : ℝ} (hd : 0 < d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s))
    (hmin : ∀ x : ℤ → ℝ, Memℓp x 2 →
      (∑' k, balancedActionTerm d s k) ≤ ∑' k, balancedActionTerm d (fun k => s k+x k) k) :
    IsSelfAdjoint (balancedHessianOperator d s hs) ∧
      (∀ x : LatticeL2,
        inner ℝ x (balancedHessianOperator d s hs x)=balancedQuadraticForm d s x ∧
        0 ≤ inner ℝ x (balancedHessianOperator d s hs x)) ∧
      Module.rank ℝ (LinearMap.ker (balancedHessianOperator d s hs).toLinearMap) ≤ 1 ∧
      (∀ (x : LatticeL2) (t : ℝ),
        (∑' k, balancedActionTerm d (fun j => s j+t*x j) k)+
            (∑' k, balancedActionTerm d (fun j => s j-t*x j) k)-2*(∑' k, balancedActionTerm d s k)=
          t^2*inner ℝ x (balancedHessianOperator d s hs x)+t^4/2*(∑' k, (x k)^4)) ∧
      (∀ b : ℝ, 0 ≤ b → b ≤ 1 →
        Memℓp (fun k => s (k+1)-s k) 2 ∧ Memℓp (fun k => f b (s k)) 2) := by
  refine ⟨balanced_hessian_self_adjoint d s hs,
    fun x => ⟨balanced_hessian_quadratic_pairing d s hs x,
      balanced_hessian_nonnegative_of_minimum hd.le hs hsum hmin x⟩,
    balanced_hessian_kernel_rank_le_one hd.ne' s hs,?_,?_⟩
  · intro x t
    rw [balanced_hessian_quadratic_pairing]
    exact balanced_action_symmetric_variation hd.le hs hsum (lp.memℓp x) t
  · intro b hb hb1
    exact balanced_relative_linear_coefficients hd hb hb1 hs hsum

end
end Pinning.Lattice
