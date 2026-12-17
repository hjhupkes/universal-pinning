import Pinning.ContinuumSlopes
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def sampleL (b : ℝ) := max (Real.sqrt (1-b)/b) (Real.sqrt b/(1-b))
def sampleK (b : ℝ) := 1+4*max ((1-b)^2/b) (b^2/(1-b))
def IsSampleProfile (b : ℝ) (Z : ℝ → ℝ) : Prop :=
  Z=continuumLow b ∨ Z=continuumHigh b

theorem sampleL_nonneg {b : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) : 0 ≤ sampleL b := by
  exact (div_nonneg (Real.sqrt_nonneg _) hb₀.le).trans (le_max_left _ _)

theorem sample_profile_calculus {b : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z) :
    ∀ x, 0 ≤ x → (0 < Z x ∧ Z x < 1) ∧
      HasDerivAt Z (deriv Z x) x ∧ HasDerivAt (deriv Z) (-f b (Z x)) x := by
  rcases hZ with rfl | rfl
  · intro x hx
    have h := ((continuumLow_properties hb₀ hb₁).2.2.1 x hx)
    exact ⟨⟨h.1,h.2.1⟩,(cubicTail_hasDerivAt hb₀ hb₁ hx).differentiableAt.hasDerivAt,h.2.2.2⟩
  · intro x hx
    have h := ((continuumHigh_properties hb₀ hb₁).2.2.1 x hx)
    have hd := (cubicTail_hasDerivAt (show 0 < 1-b by linarith)
      (show 1-b < 1 by linarith) hx).const_sub 1
    exact ⟨⟨h.1,h.2.1⟩,hd.differentiableAt.hasDerivAt,h.2.2.2⟩

theorem low_weighted_slope {b u v : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1)
    (hu₀ : 0 ≤ u) (hu : u ≤ b) (hv : |v| ≤ Real.sqrt b*u) :
    |v| ≤ (Real.sqrt b/(1-b))*weight u := by
  have hden : 0 < 1-b := by linarith
  apply hv.trans
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hden).mpr
  have h := mul_nonneg (mul_nonneg (Real.sqrt_nonneg b) hu₀) (sub_nonneg.mpr hu)
  dsimp [weight]; nlinarith

theorem high_weighted_slope {b u v : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1)
    (hu : b ≤ u) (hu₁ : u ≤ 1) (hv : |v| ≤ Real.sqrt (1-b)*(1-u)) :
    |v| ≤ (Real.sqrt (1-b)/b)*weight u := by
  apply hv.trans
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hb₀).mpr
  have h := mul_nonneg (mul_nonneg (Real.sqrt_nonneg (1-b))
    (sub_nonneg.mpr hu₁)) (sub_nonneg.mpr hu)
  dsimp [weight]; nlinarith

theorem sample_profile_weighted_slope {b x : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z) (hx : 0 ≤ x) :
    |deriv Z x| ≤ sampleL b*weight (Z x) := by
  have hr := (sample_profile_calculus hb₀ hb₁ hZ x hx).1
  have hw := weight_nonneg hr.1.le hr.2.le
  rcases hZ with rfl | rfl
  · have hY := cubicTail_bounds hb₀ hb₁ hx
    exact (low_weighted_slope hb₀ hb₁ hY.1.le hY.2.1
      (continuum_profile_slope_bounds hb₀ hb₁ hx).1).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hw)
  · have hX := cubicTail_bounds (show 0 < 1-b by linarith) (show 1-b < 1 by linarith) hx
    have hu : b ≤ continuumHigh b x := by dsimp [continuumHigh]; linarith [hX.2.1]
    exact (high_weighted_slope hb₀ hb₁ hu hr.2.le
      (continuum_profile_slope_bounds hb₀ hb₁ hx).2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)

theorem log_weight_hasDerivAt {Z : ℝ → ℝ} {x v : ℝ}
    (hd : HasDerivAt Z v x) (hr : 0 < Z x ∧ Z x < 1) :
    HasDerivAt (fun t => Real.log (weight (Z t)))
      (v*(1-2*Z x)/weight (Z x)) x := by
  have hw := hd.mul ((hasDerivAt_const x (1:ℝ)).sub hd)
  have hl := hw.log (ne_of_gt (weight_pos hr.1 hr.2))
  convert hl using 1 <;> (try funext t) <;> (try dsimp [weight]) <;> ring

theorem log_weight_slope_bound {Z : ℝ → ℝ} {x L : ℝ}
    (hd : HasDerivAt Z (deriv Z x) x) (hr : 0 < Z x ∧ Z x < 1)
    (hv : |deriv Z x| ≤ L*weight (Z x)) :
    |deriv (fun t => Real.log (weight (Z t))) x| ≤ L := by
  rw [(log_weight_hasDerivAt hd hr).deriv,abs_div,abs_mul,
    abs_of_pos (weight_pos hr.1 hr.2)]
  apply (div_le_iff₀ (weight_pos hr.1 hr.2)).mpr
  have hm : |1-2*Z x| ≤ 1 := abs_le.mpr ⟨by linarith [hr.2],by linarith [hr.1]⟩
  exact ((mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans_eq (mul_one _)).trans hv

theorem sample_profile_log_weight_bound {b x : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z) (hx : 0 ≤ x) :
    |deriv (fun t => Real.log (weight (Z t))) x| ≤ sampleL b :=
  log_weight_slope_bound (sample_profile_calculus hb₀ hb₁ hZ x hx).2.1
    (sample_profile_calculus hb₀ hb₁ hZ x hx).1
    (sample_profile_weighted_slope hb₀ hb₁ hZ hx)

theorem sample_profile_log_lipschitz {b : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z) :
    LipschitzOnWith ⟨sampleL b,sampleL_nonneg hb₀ hb₁⟩
      (fun t => Real.log (weight (Z t))) (Set.Ici 0) := by
  apply (convex_Ici (0:ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := fun x => deriv (fun t => Real.log (weight (Z t))) x)
  · intro x hx
    exact (log_weight_hasDerivAt (sample_profile_calculus hb₀ hb₁ hZ x hx).2.1
      (sample_profile_calculus hb₀ hb₁ hZ x hx).1).differentiableAt.hasDerivAt.hasDerivWithinAt
  · intro x hx
    apply NNReal.coe_le_coe.mp
    exact sample_profile_log_weight_bound hb₀ hb₁ hZ hx

theorem sample_profile_weight_transfer {b x y : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    weight (Z y) ≤ Real.exp (sampleL b*|y-x|)*weight (Z x) := by
  have hdist := (sample_profile_log_lipschitz hb₀ hb₁ hZ).dist_le_mul y hy x hx
  change |Real.log (weight (Z y))-Real.log (weight (Z x))| ≤ sampleL b*|y-x| at hdist
  have hle := (le_abs_self _).trans hdist
  have hex := Real.exp_le_exp.mpr (show Real.log (weight (Z y)) ≤
      Real.log (weight (Z x))+sampleL b*|y-x| by linarith)
  have hxr := (sample_profile_calculus hb₀ hb₁ hZ x hx).1
  have hyr := (sample_profile_calculus hb₀ hb₁ hZ y hy).1
  rw [Real.exp_add,Real.exp_log (weight_pos hxr.1 hxr.2),
    Real.exp_log (weight_pos hyr.1 hyr.2)] at hex
  simpa [mul_comm] using hex

end
end Pinning.Lattice
