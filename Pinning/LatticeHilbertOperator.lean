import Pinning.BalancedQuadratic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

abbrev LatticeL2 := lp (fun _ : ℤ => ℝ) 2

theorem lattice_l2_norm_sq (x : LatticeL2) : ‖x‖^2=∑' k, (x k)^2 := by
  simpa [Real.norm_eq_abs,Real.rpow_two,ENNReal.toReal_ofNat] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ENNReal).toReal) x

def latticeShiftLinear (j : ℤ) : LatticeL2 →ₗ[ℝ] LatticeL2 where
  toFun x := ⟨fun k => x (k+j),memℓp_gen (by
    have h := (real_l2_squares_summable (lp.memℓp x)).comp_injective
      (fun k l (h : k+j=l+j) => by omega)
    simpa [Real.norm_eq_abs,Real.rpow_two,ENNReal.toReal_ofNat,Function.comp_def] using h)⟩
  map_add' x y := by apply Subtype.ext; funext k; rfl
  map_smul' r x := by apply Subtype.ext; funext k; rfl

theorem lattice_shift_norm (j : ℤ) (x : LatticeL2) : ‖latticeShiftLinear j x‖=‖x‖ := by
  have hs := lattice_l2_norm_sq (latticeShiftLinear j x)
  have he := (Equiv.addRight j).tsum_eq (fun k => (x k)^2)
  change (∑' k, (x (k+j))^2)=(∑' k, (x k)^2) at he
  change ‖latticeShiftLinear j x‖^2=(∑' k, (x (k+j))^2) at hs
  rw [he,← lattice_l2_norm_sq] at hs
  nlinarith [norm_nonneg (latticeShiftLinear j x),norm_nonneg x]

def latticeShift (j : ℤ) : LatticeL2 →L[ℝ] LatticeL2 :=
  (latticeShiftLinear j).mkContinuous 1 (fun x => by simp [lattice_shift_norm])

theorem lattice_shift_apply (j k : ℤ) (x : LatticeL2) : latticeShift j x k=x (k+j) := rfl

theorem lattice_shift_inner (j : ℤ) (x y : LatticeL2) :
    inner ℝ (latticeShift j x) y = inner ℝ x (latticeShift (-j) y) := by
  simp only [lp.inner_eq_tsum,Real.inner_apply,lattice_shift_apply]
  have he := (Equiv.addRight j).tsum_eq (fun k => x k*y (k-j))
  change (∑' k, x (k+j)*y (k+j-j))=(∑' k, x k*y (k-j)) at he
  simpa [sub_eq_add_neg,add_assoc] using he

/-- The bounded diagonal map with the actual balanced cubic derivative. -/
def balancedDerivativeDiagonal (s : ℤ → ℝ) (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) :
    LatticeL2 →L[ℝ] LatticeL2 :=
  lp.mapCLM 2 (fun k => (f' (1/2) (s k)) • ContinuousLinearMap.id ℝ ℝ)
    (show (0:ℝ)≤1/2 by norm_num) (fun k => by
      simpa only [norm_smul,ContinuousLinearMap.norm_id,Real.norm_eq_abs,mul_one] using
        balanced_cubic_derivative_bound (hs k).1 (hs k).2)

theorem balanced_derivative_diagonal_apply (s : ℤ → ℝ) (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (x : LatticeL2) (k : ℤ) : balancedDerivativeDiagonal s hs x k=f' (1/2) (s k)*x k := rfl

theorem balanced_derivative_diagonal_inner (s : ℤ → ℝ) (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (x y : LatticeL2) :
    inner ℝ (balancedDerivativeDiagonal s hs x) y = inner ℝ x (balancedDerivativeDiagonal s hs y) := by
  simp only [lp.inner_eq_tsum,Real.inner_apply,balanced_derivative_diagonal_apply]
  apply tsum_congr
  intro k
  ring

/-- The manuscript operator A=-d Delta-f'_{1/2}(s) on the full Hilbert space. -/
def balancedHessianOperator (d : ℝ) (s : ℤ → ℝ) (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) :
    LatticeL2 →L[ℝ] LatticeL2 :=
  d • ((2:ℝ) • ContinuousLinearMap.id ℝ LatticeL2-latticeShift (-1)-latticeShift 1)-
    balancedDerivativeDiagonal s hs

theorem balanced_hessian_operator_apply (d : ℝ) (s : ℤ → ℝ) (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (x : LatticeL2) (k : ℤ) :
    balancedHessianOperator d s hs x k= -linearizedLine (1/2) d s x k := by
  change d*(2*x k-x (k+(-1))-x (k+1))-f' (1/2) (s k)*x k= _
  dsimp [linearizedLine]
  ring

theorem balanced_hessian_self_adjoint (d : ℝ) (s : ℤ → ℝ) (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) :
    IsSelfAdjoint (balancedHessianOperator d s hs) := by
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro x y
  change inner ℝ (d • ((2:ℝ) • x-latticeShift (-1) x-latticeShift 1 x)-balancedDerivativeDiagonal s hs x) y =
    inner ℝ x (d • ((2:ℝ) • y-latticeShift (-1) y-latticeShift 1 y)-balancedDerivativeDiagonal s hs y)
  simp only [inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right]
  rw [lattice_shift_inner,lattice_shift_inner,balanced_derivative_diagonal_inner]
  simp only [neg_neg]
  ring

end
end Pinning.Lattice
