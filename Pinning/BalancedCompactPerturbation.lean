import Pinning.LatticeCompactDiagonal
import Pinning.BalancedFiniteEnergy

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def balancedBaseOperator (d : ℝ) : LatticeL2 →L[ℝ] LatticeL2 :=
  d • ((2:ℝ) • ContinuousLinearMap.id ℝ LatticeL2-latticeShift (-1)-latticeShift 1)+
    (1/2:ℝ) • ContinuousLinearMap.id ℝ LatticeL2

def balancedPerturbationCoefficient (s : ℤ → ℝ) (k : ℤ) : ℝ := -f' (1/2) (s k)-1/2

theorem balanced_base_operator_apply (d : ℝ) (x : LatticeL2) (k : ℤ) :
    balancedBaseOperator d x k = -d*(x (k-1)-2*x k+x (k+1))+(1/2)*x k := by
  change d*(2*x k-x (k+(-1))-x (k+1))+(1/2)*x k= _
  simp only [show k+(-1)=k-1 by omega]
  ring

theorem balanced_perturbation_coefficient_bound {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (k : ℤ) : |balancedPerturbationCoefficient s k| ≤ 1 := by
  have h := abs_le.mp (balanced_cubic_derivative_bound (hs k).1 (hs k).2)
  rw [abs_le]
  dsimp [balancedPerturbationCoefficient]
  constructor <;> linarith

theorem balanced_perturbation_square_identity (s : ℤ → ℝ) (k : ℤ) :
    (balancedPerturbationCoefficient s k)^2=36*balancedWell (s k) := by
  dsimp [balancedPerturbationCoefficient,balancedWell,f']
  ring

theorem balanced_perturbation_coefficient_l2 {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hsum : Summable (balancedActionTerm d s)) : Memℓp (balancedPerturbationCoefficient s) 2 := by
  have hw := (balanced_finite_action_well_summable hd hsum).mul_left 36
  have hsq : Summable (fun k => (balancedPerturbationCoefficient s k)^2) := by
    simp_rw [balanced_perturbation_square_identity]
    exact hw
  apply memℓp_gen
  simpa [Real.norm_eq_abs,Real.rpow_two,ENNReal.toReal_ofNat] using hsq

theorem balanced_perturbation_coefficient_zero {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hsum : Summable (balancedActionTerm d s)) :
    Filter.Tendsto (balancedPerturbationCoefficient s) Filter.cofinite (nhds 0) :=
  real_l2_sequence_tendsto_cofinite_zero (balanced_perturbation_coefficient_l2 hd hsum)

theorem balanced_hessian_perturbation_identity (d : ℝ) (s : ℤ → ℝ)
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) :
    balancedHessianOperator d s hs-balancedBaseOperator d =
      latticeDiagonal (balancedPerturbationCoefficient s) (show (0:ℝ)≤1 by norm_num)
        (balanced_perturbation_coefficient_bound hs) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  funext k
  change balancedHessianOperator d s hs x k-balancedBaseOperator d x k = _
  rw [balanced_hessian_operator_apply,balanced_base_operator_apply,lattice_diagonal_apply]
  dsimp [balancedPerturbationCoefficient,linearizedLine]
  ring

/-- Compactness for the actual operator difference in the manuscript.
    Finite action supplies coefficient decay; no spectral theorem or
    unverified tail estimate is imported. -/
theorem balanced_hessian_compact_perturbation {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s)) :
    IsCompactOperator (balancedHessianOperator d s hs-balancedBaseOperator d) := by
  rw [balanced_hessian_perturbation_identity]
  exact lattice_diagonal_compact _ (by norm_num) (balanced_perturbation_coefficient_bound hs)
    (balanced_perturbation_coefficient_zero hd hsum)

theorem balanced_hessian_finite_approximation {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s)) :
    Filter.Tendsto (finiteLatticeDiagonal (balancedPerturbationCoefficient s)) Filter.atTop
      (nhds (balancedHessianOperator d s hs-balancedBaseOperator d)) := by
  rw [balanced_hessian_perturbation_identity]
  exact lattice_diagonal_finite_approximation _ (by norm_num) (balanced_perturbation_coefficient_bound hs)
    (balanced_perturbation_coefficient_zero hd hsum)

end
end Pinning.Lattice
