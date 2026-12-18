import Pinning.LatticeWronskian
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder

set_option autoImplicit false
noncomputable section
namespace Pinning.Lattice

def balancedQuadraticTerm (d : ℝ) (s x : ℤ → ℝ) (k : ℤ) : ℝ :=
  d*(x (k+1)-x k)^2-f' (1/2) (s k)*(x k)^2

def balancedQuadraticForm (d : ℝ) (s x : ℤ → ℝ) : ℝ :=
  ∑' k, balancedQuadraticTerm d s x k

theorem balanced_cubic_derivative_bound {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    |f' (1/2) r| ≤ 1/2 := by
  rw [abs_le]
  dsimp [f']
  have h := mul_nonneg hr (sub_nonneg.mpr hr1)
  constructor <;> nlinarith [sq_nonneg (r-1/2)]

theorem l2_difference_squares_summable {x : ℤ → ℝ} (hx : Memℓp x 2) :
    Summable (fun k => (x (k+1)-x k)^2) := by
  have hs := real_l2_squares_summable hx
  have hshift : Summable (fun k : ℤ => (x (k+1))^2) :=
    hs.comp_injective (fun i j hij => by omega)
  apply Summable.of_nonneg_of_le (fun k => sq_nonneg _)
    (fun k => show (x (k+1)-x k)^2 ≤ 2*(x (k+1))^2+2*(x k)^2 from by
      nlinarith [add_sq_le (a:=x (k+1)) (b:= -x k)])
  exact (hshift.mul_left 2).add (hs.mul_left 2)

theorem balanced_quadratic_summable {d : ℝ} {s x : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hx : Memℓp x 2) :
    Summable (balancedQuadraticTerm d s x) := by
  have hsq := real_l2_squares_summable hx
  have hp : Summable (fun k => f' (1/2) (s k)*(x k)^2) := by
    apply (hsq.mul_left (1/2)).of_norm_bounded
    intro k
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (x k))]
    exact mul_le_mul_of_nonneg_right (balanced_cubic_derivative_bound (hs k).1 (hs k).2) (sq_nonneg _)
  exact ((l2_difference_squares_summable hx).mul_left d).sub hp

theorem l2_fourth_powers_summable {x : ℤ → ℝ} (hx : Memℓp x 2) :
    Summable (fun k => (x k)^4) := by
  have hs := real_l2_squares_summable hx
  let M : ℝ := ∑' k, (x k)^2
  have hb : ∀ k, (x k)^2 ≤ M := fun k => hs.le_tsum k (fun j _ => sq_nonneg _)
  apply Summable.of_nonneg_of_le (fun k => by positivity)
    (fun k => show (x k)^4 ≤ M*(x k)^2 from by
      nlinarith [mul_le_mul_of_nonneg_right (hb k) (sq_nonneg (x k))])
  exact hs.mul_left M

theorem balanced_action_symmetric_term_identity (d t : ℝ) (s x : ℤ → ℝ) (k : ℤ) :
    balancedActionTerm d (fun j => s j+t*x j) k+
        balancedActionTerm d (fun j => s j-t*x j) k-2*balancedActionTerm d s k =
      t^2*balancedQuadraticTerm d s x k+t^4/2*(x k)^4 := by
  dsimp [balancedActionTerm,balancedWell,balancedQuadraticTerm,f']
  ring

/-- Exact symmetric variation of the actual infinite action. All series
    in the identity are proved summable from the displayed assumptions. -/
theorem balanced_action_symmetric_variation {d : ℝ} (hd : 0 ≤ d) {s x : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s))
    (hx : Memℓp x 2) (t : ℝ) :
    (∑' k, balancedActionTerm d (fun j => s j+t*x j) k)+
        (∑' k, balancedActionTerm d (fun j => s j-t*x j) k)-2*(∑' k, balancedActionTerm d s k) =
      t^2*balancedQuadraticForm d s x+t^4/2*(∑' k, (x k)^4) := by
  have hplus : Memℓp (fun k => t*x k) 2 := hx.const_mul t
  have hminus : Memℓp (fun k => -t*x k) 2 := hx.const_mul (-t)
  have hp := balanced_l2_perturbation_summable hd hs hsum hplus
  have hm := balanced_l2_perturbation_summable hd hs hsum hminus
  have hmeq : (fun k => s k+(-t)*x k)=(fun k => s k-t*x k) := by funext k; ring
  rw [hmeq] at hm
  rw [← hp.tsum_add hm,← tsum_mul_left,← (hp.add hm).tsum_sub (hsum.mul_left 2)]
  simp_rw [balanced_action_symmetric_term_identity]
  rw [((balanced_quadratic_summable hs hx).mul_left (t^2)).tsum_add
    ((l2_fourth_powers_summable hx).mul_left (t^4/2)),tsum_mul_left,tsum_mul_left]
  rfl

/-- Nonnegativity is derived from the full affine action minimum, with
    no spectral assumption or assumed differentiability of a series. -/
theorem balanced_quadratic_nonneg_of_minimum {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s))
    (hmin : ∀ x : ℤ → ℝ, Memℓp x 2 →
      (∑' k, balancedActionTerm d s k) ≤ ∑' k, balancedActionTerm d (fun k => s k+x k) k)
    (x : ℤ → ℝ) (hx : Memℓp x 2) : 0 ≤ balancedQuadraticForm d s x := by
  have hbound : ∀ t : ℝ, t ≠ 0 →
      0 ≤ balancedQuadraticForm d s x+t^2/2*(∑' k, (x k)^4) := by
    intro t ht
    have hp := hmin (fun k => t*x k) (hx.const_mul t)
    have hm := hmin (fun k => -t*x k) (hx.const_mul (-t))
    have hmeq : (fun k => s k+(-t)*x k)=(fun k => s k-t*x k) := by funext k; ring
    rw [hmeq] at hm
    have he := balanced_action_symmetric_variation hd hs hsum hx t
    have hz : 0 ≤ t^2*(balancedQuadraticForm d s x+t^2/2*(∑' k, (x k)^4)) := by
      nlinarith [he]
    exact nonneg_of_mul_nonneg_right hz (sq_pos_of_ne_zero ht)
  have hc : Continuous (fun t : ℝ => balancedQuadraticForm d s x+t^2/2*(∑' k, (x k)^4)) := by fun_prop
  have hl := hc.continuousWithinAt (s:=Set.Ioi 0) (x:=0)
  have hn : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0),
      0 ≤ balancedQuadraticForm d s x+t^2/2*(∑' k, (x k)^4) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hbound t (ne_of_gt ht)
  have h := ge_of_tendsto hl hn
  simpa using h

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

/-- The Hessian of the balanced action on the lattice Hilbert space. -/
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

theorem balanced_hessian_quadratic_pairing (d : ℝ) (s : ℤ → ℝ)
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (x : LatticeL2) :
    inner ℝ x (balancedHessianOperator d s hs x)=balancedQuadraticForm d s x := by
  have hpot : Summable (fun k => f' (1/2) (s k)*(x k)^2) := by
    have hh := lp.summable_inner (𝕜:=ℝ) x (balancedDerivativeDiagonal s hs x)
    simp only [Real.inner_apply,balanced_derivative_diagonal_apply] at hh
    convert hh using 1
    funext k
    ring
  have hq : balancedQuadraticForm d s x =
      d*(∑' k, (x (k+1)-x k)^2)-(∑' k, f' (1/2) (s k)*(x k)^2) := by
    unfold balancedQuadraticForm balancedQuadraticTerm
    rw [((l2_difference_squares_summable (lp.memℓp x)).mul_left d).tsum_sub hpot,tsum_mul_left]
  have hdiff : (∑' k, (x (k+1)-x k)^2)=‖latticeShift 1 x-x‖^2 := by
    rw [lattice_l2_norm_sq]
    rfl
  have hp : (∑' k, f' (1/2) (s k)*(x k)^2)=inner ℝ x (balancedDerivativeDiagonal s hs x) := by
    rw [lp.inner_eq_tsum]
    apply tsum_congr
    intro k
    rw [Real.inner_apply,balanced_derivative_diagonal_apply]
    ring
  have hnorm : ‖latticeShift 1 x‖=‖x‖ := lattice_shift_norm 1 x
  rw [hq,hdiff,hp,norm_sub_sq_real,hnorm]
  have hadj : inner ℝ x (latticeShift (-1) x)=inner ℝ x (latticeShift 1 x) := by
    rw [← lattice_shift_inner (1:ℤ) x x]
    exact real_inner_comm _ _
  change inner ℝ x (d • ((2:ℝ) • x-latticeShift (-1) x-latticeShift 1 x)-
    balancedDerivativeDiagonal s hs x)=_
  simp only [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hadj]
  rw [real_inner_comm x (latticeShift 1 x)]
  ring

theorem balanced_hessian_nonnegative_of_minimum {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s))
    (hmin : ∀ x : ℤ → ℝ, Memℓp x 2 →
      (∑' k, balancedActionTerm d s k) ≤ ∑' k, balancedActionTerm d (fun k => s k+x k) k)
    (x : LatticeL2) : 0 ≤ inner ℝ x (balancedHessianOperator d s hs x) := by
  rw [balanced_hessian_quadratic_pairing]
  exact balanced_quadratic_nonneg_of_minimum hd hs hsum hmin x (lp.memℓp x)

/-- The operator kernel is exactly the square-summable recurrence kernel,
    so the earlier Wronskian theorem applies to this actual operator. -/
theorem balanced_hessian_kernel_proportional {d : ℝ} (hd : d ≠ 0) (s : ℤ → ℝ)
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) {x y : LatticeL2}
    (hx : balancedHessianOperator d s hs x=0) (hy : balancedHessianOperator d s hs y=0)
    (hx0 : x ≠ 0) : ∃ c : ℝ, y=c • x := by
  have hxrec : ∀ k, linearizedLine (1/2) d s x k=0 := by
    intro k
    have h := congrArg (fun z : LatticeL2 => z k) hx
    rw [balanced_hessian_operator_apply] at h
    simpa using h
  have hyrec : ∀ k, linearizedLine (1/2) d s y k=0 := by
    intro k
    have h := congrArg (fun z : LatticeL2 => z k) hy
    rw [balanced_hessian_operator_apply] at h
    simpa using h
  have hn : ∃ j, x j ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hx0
    apply Subtype.ext
    funext j
    exact hh j
  obtain ⟨c,hc⟩ := l2_linearized_kernel_proportional hd hxrec hyrec (lp.memℓp x) (lp.memℓp y) hn
  refine ⟨c,?_⟩
  apply Subtype.ext
  funext k
  exact hc k

end Pinning.Lattice
