import Pinning.CubicTail

set_option autoImplicit false
open scoped ContDiff
namespace Pinning.Lattice
noncomputable section

def tailCoefficient (p : ℝ) := 2/(tailB p+tailE p)

theorem tailW_normalized_identity (p x : ℝ) :
    tailW p x*Real.exp (-(Real.sqrt p*x)) =
      tailA p*Real.exp (-(Real.sqrt p*x))+(tailB p+tailE p)/2+
        (tailB p-tailE p)/2*(Real.exp (-(Real.sqrt p*x)))^2 := by
  dsimp [tailW]
  rw [Real.cosh_eq,Real.sinh_eq,Real.exp_neg]
  field_simp
  ring

theorem cubicTail_asymptotic {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    0 < tailCoefficient p ∧
      Filter.Tendsto (fun x => cubicTail p x/Real.exp (-(Real.sqrt p*x)))
        Filter.atTop (nhds (tailCoefficient p)) := by
  obtain ⟨_,hB,hE,_,_⟩ := tail_coefficients hp₀ hp₁
  have hpos : 0 < (tailB p+tailE p)/2 := by positivity
  have he : Filter.Tendsto (fun x : ℝ => Real.exp (-(Real.sqrt p*x)))
      Filter.atTop (nhds 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.const_mul_atTop (Real.sqrt_pos.mpr hp₀) Filter.tendsto_id)
  have hW : Filter.Tendsto (fun x => tailW p x*Real.exp (-(Real.sqrt p*x)))
      Filter.atTop (nhds ((tailB p+tailE p)/2)) := by
    simp_rw [tailW_normalized_identity]
    simpa using ((he.const_mul (tailA p)).add_const ((tailB p+tailE p)/2)).add
      ((he.pow 2).const_mul ((tailB p-tailE p)/2))
  refine ⟨by unfold tailCoefficient; positivity, ?_⟩
  have hi := hW.inv₀ hpos.ne'
  convert hi using 1
  · funext x
    simp [cubicTail,div_eq_mul_inv,mul_comm]
  · unfold tailCoefficient; field_simp

theorem cubicTail_limit {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    Filter.Tendsto (cubicTail p) Filter.atTop (nhds 0) := by
  have he : Filter.Tendsto (fun x : ℝ => Real.exp (-(Real.sqrt p*x)))
      Filter.atTop (nhds 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.const_mul_atTop (Real.sqrt_pos.mpr hp₀) Filter.tendsto_id)
  have h := (cubicTail_asymptotic hp₀ hp₁).2.mul he
  simpa using h

theorem cubicTail_derivative_equation {p x : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hx : 0 ≤ x) :
    HasDerivAt (deriv (cubicTail p)) (-f p (cubicTail p x)) x := by
  have hwpos : 0 < tailW p x := (one_div_pos.mpr hp₀).trans_le (tailW_bounds hp₀ hp₁ hx).1
  have hn := (tailW_hasDerivAt p x).continuousAt.eventually_ne hwpos.ne'
  have heq : ∀ᶠ t in nhds x, deriv (cubicTail p) t=cubicTailSlope p t := by
    filter_upwards [hn] with t ht
    have hd : HasDerivAt (cubicTail p) (cubicTailSlope p t) t := by
      convert (tailW_hasDerivAt p t).inv ht using 1
      · rfl
      · rfl
    exact hd.deriv
  exact (cubicTailSlope_hasDerivAt hp₀ hp₁ hx).congr_of_eventuallyEq heq

def continuumLow (b : ℝ) := cubicTail b
def continuumHigh (b x : ℝ) := 1-cubicTail (1-b) x

theorem continuumLow_properties {b : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) :
    continuumLow b 0=b ∧ ContDiffOn ℝ ∞ (continuumLow b) (Set.Ici 0) ∧
      (∀ x, 0 ≤ x → 0 < continuumLow b x ∧ continuumLow b x < 1 ∧
        deriv (continuumLow b) x < 0 ∧
        HasDerivAt (deriv (continuumLow b)) (-f b (continuumLow b x)) x) ∧
      Filter.Tendsto (continuumLow b) Filter.atTop (nhds 0) ∧
      (0 < tailCoefficient b ∧
        Filter.Tendsto (fun x => continuumLow b x/Real.exp (-(Real.sqrt b*x)))
          Filter.atTop (nhds (tailCoefficient b))) := by
  refine ⟨cubicTail_initial hb₀,cubicTail_contDiffOn hb₀ hb₁,?_,
    cubicTail_limit hb₀ hb₁,cubicTail_asymptotic hb₀ hb₁⟩
  intro x hx
  have hr := cubicTail_bounds hb₀ hb₁ hx
  exact ⟨hr.1,hr.2.1.trans_lt hb₁,
    (cubicTail_hasDerivAt hb₀ hb₁ hx).deriv.trans_lt hr.2.2,
    cubicTail_derivative_equation hb₀ hb₁ hx⟩

theorem continuumHigh_properties {b : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) :
    continuumHigh b 0=b ∧ ContDiffOn ℝ ∞ (continuumHigh b) (Set.Ici 0) ∧
      (∀ x, 0 ≤ x → 0 < continuumHigh b x ∧ continuumHigh b x < 1 ∧
        deriv (continuumHigh b) x > 0 ∧
        HasDerivAt (deriv (continuumHigh b)) (-f b (continuumHigh b x)) x) ∧
      Filter.Tendsto (continuumHigh b) Filter.atTop (nhds 1) ∧
      (0 < tailCoefficient (1-b) ∧
        Filter.Tendsto (fun x => (1-continuumHigh b x)/Real.exp (-(Real.sqrt (1-b)*x)))
          Filter.atTop (nhds (tailCoefficient (1-b)))) := by
  have hp₀ : 0 < 1-b := by linarith
  have hp₁ : 1-b < 1 := by linarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [continuumHigh,cubicTail_initial hp₀]
  · exact contDiffOn_const.sub (cubicTail_contDiffOn hp₀ hp₁)
  · intro x hx
    have hr := cubicTail_bounds hp₀ hp₁ hx
    have hd := (cubicTail_hasDerivAt hp₀ hp₁ hx).const_sub 1
    have hdeq : ∀ᶠ t in nhds x, deriv (continuumHigh b) t = -deriv (cubicTail (1-b)) t := by
      have hwpos : 0 < tailW (1-b) x :=
        (one_div_pos.mpr hp₀).trans_le (tailW_bounds hp₀ hp₁ hx).1
      filter_upwards [(tailW_hasDerivAt (1-b) x).continuousAt.eventually_ne hwpos.ne'] with t ht
      have hdt : HasDerivAt (cubicTail (1-b)) (cubicTailSlope (1-b) t) t := by
        convert (tailW_hasDerivAt (1-b) t).inv ht using 1
        · rfl
        · rfl
      exact ((hdt.const_sub 1).deriv).trans (congrArg Neg.neg hdt.deriv.symm)
    refine ⟨by dsimp [continuumHigh]; linarith [hr.2.1],
      by dsimp [continuumHigh]; linarith [hr.1],?_,?_⟩
    · change deriv (fun t => 1-cubicTail (1-b) t) x > 0
      rw [hd.deriv]; exact neg_pos.mpr hr.2.2
    · have hdd := (cubicTail_derivative_equation hp₀ hp₁ hx).neg
      have hdf := hdd.congr_of_eventuallyEq hdeq
      convert hdf using 1
      dsimp [continuumHigh]
      rw [reflection]
  · have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (cubicTail_limit hp₀ hp₁)
    convert h using 1
    · rfl
    · norm_num
  · simpa [continuumHigh] using cubicTail_asymptotic hp₀ hp₁

end
end Pinning.Lattice
