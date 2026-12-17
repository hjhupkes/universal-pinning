import Pinning.BalancedHilbertMinimum

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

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

end
end Pinning.Lattice
