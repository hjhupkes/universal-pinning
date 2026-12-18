import Pinning.BalancedUnrestricted
import Mathlib.Analysis.Normed.Lp.lpSpace

set_option autoImplicit false
noncomputable section
namespace Pinning.Lattice

theorem real_l2_squares_summable {x : ℤ → ℝ} (hx : Memℓp x 2) :
    Summable (fun k => (x k)^2) := by
  have h := hx.summable (by norm_num : 0 < (2:ENNReal).toReal)
  simpa [Real.norm_eq_abs,Real.rpow_two,ENNReal.toReal_ofNat] using h

theorem real_l2_sequence_tendsto_cofinite_zero {x : ℤ → ℝ} (hx : Memℓp x 2) :
    Filter.Tendsto x Filter.cofinite (nhds 0) := by
  have hl := (real_l2_squares_summable hx).tendsto_cofinite_zero
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hl.eventually (eventually_lt_nhds (sq_pos_of_pos hε))] with k hk
  rw [Real.dist_eq,sub_zero]
  exact (sq_lt_sq₀ (abs_nonneg (x k)) hε.le).mp (by simpa using hk)

/-- A global polynomial bound, valid for every real perturbation coordinate. -/
theorem balanced_well_perturbation_bound {s x M : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hx : x^2 ≤ M) :
    balancedWell (s+x) ≤ 2*balancedWell s+(1+M)*x^2 := by
  have hc : (1-2*s)^2 ≤ 1 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs1)]
  have hb : (1-2*s-x)^2 ≤ 2*(1+M) := by
    have h := add_sq_le (a:=1-2*s) (b:= -x)
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hb (sq_nonneg x)
  have ha := add_sq_le (a:=s*(1-s)) (b:=x*(1-2*s-x))
  dsimp [balancedWell]
  nlinarith

theorem balanced_action_perturbation_bound {d : ℝ} (hd : 0 ≤ d) {s x : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) {M : ℝ} (hx : ∀ k, (x k)^2 ≤ M) (k : ℤ) :
    balancedActionTerm d (fun j => s j+x j) k ≤
      2*balancedActionTerm d s k+(2*d+1+M)*(x k)^2+2*d*(x (k+1))^2 := by
  have hw := balanced_well_perturbation_bound (hs k).1 (hs k).2 (hx k)
  have hj : ((s (k+1)+x (k+1))-(s k+x k))^2 ≤
      2*(s (k+1)-s k)^2+4*(x k)^2+4*(x (k+1))^2 := by
    have h1 := add_sq_le (a:=s (k+1)-s k) (b:=x (k+1)-x k)
    have h2 := add_sq_le (a:=x (k+1)) (b:= -x k)
    nlinarith
  have hjd := mul_le_mul_of_nonneg_left hj (show 0 ≤ d/2 by positivity)
  dsimp [balancedActionTerm]
  nlinarith

theorem balanced_l2_perturbation_summable {d : ℝ} (hd : 0 ≤ d) {s x : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s))
    (hx : Memℓp x 2) : Summable (balancedActionTerm d (fun k => s k+x k)) := by
  have hxs := real_l2_squares_summable hx
  let M : ℝ := ∑' k, (x k)^2
  have hbound : ∀ k, (x k)^2 ≤ M := fun k => hxs.le_tsum k (fun j _ => sq_nonneg _)
  have hshift : Summable (fun k : ℤ => (x (k+1))^2) :=
    hxs.comp_injective (fun i j hij => by omega)
  have hmajor : Summable (fun k => 2*balancedActionTerm d s k+
      (2*d+1+M)*(x k)^2+2*d*(x (k+1))^2) :=
    ((hsum.mul_left 2).add (hxs.mul_left (2*d+1+M))).add (hshift.mul_left (2*d))
  exact Summable.of_nonneg_of_le (fun k => balanced_action_term_nonneg hd _ k)
    (balanced_action_perturbation_bound hd hs hbound) hmajor

/-- This is the full action minimum on the actual affine square-summable
    space. The hypotheses are precisely the already checked front properties. -/
theorem balanced_front_l2_action_minimum {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s))
    (hl : Filter.Tendsto s Filter.atBot (nhds 1))
    (hr : Filter.Tendsto s Filter.atTop (nhds 0))
    (hmin : ∀ v : ℤ → ℝ, Filter.Tendsto v Filter.atBot (nhds 1) →
      Filter.Tendsto v Filter.atTop (nhds 0) → Summable (balancedActionTerm d v) →
      (∑' k, balancedActionTerm d s k) ≤ ∑' k, balancedActionTerm d v k)
    (x : ℤ → ℝ) (hx : Memℓp x 2) :
    Summable (balancedActionTerm d (fun k => s k+x k)) ∧
      (∑' k, balancedActionTerm d s k) ≤ ∑' k, balancedActionTerm d (fun k => s k+x k) k := by
  have hsumx := balanced_l2_perturbation_summable hd hs hsum hx
  have hx0 := real_l2_sequence_tendsto_cofinite_zero hx
  have hleft : Filter.Tendsto (fun k => s k+x k) Filter.atBot (nhds 1) := by
    simpa using hl.add (hx0.mono_left Filter.atBot_le_cofinite)
  have hright : Filter.Tendsto (fun k => s k+x k) Filter.atTop (nhds 0) := by
    simpa using hr.add (hx0.mono_left Filter.atTop_le_cofinite)
  exact ⟨hsumx,hmin _ hleft hright hsumx⟩

/-- Assembled form of the complete balanced variational-front lemma,
    including its affine Hilbert-space assertion. -/
theorem exists_balanced_full_action_minimum {d : ℝ} (hd : 0 < d) :
    ∃ s : ℤ → ℝ, (∀ k, 0 < s k ∧ s k < 1) ∧ Antitone s ∧
      (∀ k, s (k+1) < s k) ∧ (∀ k, lineResidual (1/2) d s k=0) ∧
      Summable (balancedActionTerm d s) ∧ (∑' k, balancedActionTerm d s k) ≤ d/2 ∧
      Filter.Tendsto s Filter.atBot (nhds 1) ∧ Filter.Tendsto s Filter.atTop (nhds 0) ∧
      (∀ v : ℤ → ℝ, Filter.Tendsto v Filter.atBot (nhds 1) →
        Filter.Tendsto v Filter.atTop (nhds 0) → Summable (balancedActionTerm d v) →
        (∑' k, balancedActionTerm d s k) ≤ ∑' k, balancedActionTerm d v k) ∧
      (∀ x : ℤ → ℝ, Memℓp x 2 →
        Summable (balancedActionTerm d (fun k => s k+x k)) ∧
        (∑' k, balancedActionTerm d s k) ≤ ∑' k, balancedActionTerm d (fun k => s k+x k) k) := by
  obtain ⟨s,hr,hm,hstep,hstat,hsum,hbound,hl,hrgt,hmin⟩ :=
    exists_unrestricted_balanced_stationary_front hd
  exact ⟨s,hr,hm,hstep,hstat,hsum,hbound,hl,hrgt,hmin,
    fun x hx => balanced_front_l2_action_minimum hd.le
      (fun k => ⟨(hr k).1.le,(hr k).2.le⟩) hsum hl hrgt hmin x hx⟩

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

end Pinning.Lattice
