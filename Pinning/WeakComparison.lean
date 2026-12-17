import Pinning.AbsoluteComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
open MeasureTheory
namespace Pinning.Lattice
noncomputable section

/-- Integral comparison on the complete junction for absolutely continuous
    coordinates and differential inequalities almost everywhere in time. -/
theorem ac_junction_comparison {a d T : ℝ} {u v du dv : ℝ → Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (hT : 0 ≤ T)
    (huc : ∀ x, AbsolutelyContinuousOnInterval (fun t => u t x) 0 T)
    (hvc : ∀ x, AbsolutelyContinuousOnInterval (fun t => v t x) 0 T)
    (hu : ∀ x, ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
      HasDerivAt (fun s => u s x) (du t x) t ∧ du t x ≤ residual a d (u t) x)
    (hv : ∀ x, ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
      HasDerivAt (fun s => v s x) (dv t x) t ∧ residual a d (v t) x ≤ dv t x)
    (hur : ∀ x t, t ∈ Set.Icc 0 T → 0 ≤ u t x ∧ u t x ≤ 1)
    (hvr : ∀ x t, t ∈ Set.Icc 0 T → 0 ≤ v t x ∧ v t x ≤ 1)
    (hini : ∀ x, u 0 x ≤ v 0 x) :
    ∀ x t, t ∈ Set.Icc 0 T → u t x ≤ v t x := by
  let K := 3*d+1
  let M := 3*d+2
  let z : ℝ → Vertex → ℝ := fun t x => Real.exp (K*t)*(u t x-v t x)
  let dz : ℝ → Vertex → ℝ := fun t x => Real.exp (K*t)*
    (du t x-dv t x+K*(u t x-v t x))
  have hK : 0 ≤ K := by dsimp [K]; linarith
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hexp : ContDiff ℝ 1 (fun t : ℝ => Real.exp (K*t)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hzac : ∀ x, AbsolutelyContinuousOnInterval (fun t => z t x) 0 T :=
    fun x => hexp.contDiffOn.absolutelyContinuousOnInterval.mul ((huc x).sub (hvc x))
  have hzd : ∀ x, ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
      HasDerivAt (fun s => z s x) (dz t x) t := by
    intro x
    filter_upwards [hu x, hv x] with t htu htv ht
    have he := (Real.hasDerivAt_exp (K*t)).comp t ((hasDerivAt_id t).const_mul K)
    convert he.mul ((htu ht).1.sub (htv ht).1) using 1 <;>
      (try funext s) <;> (try dsimp [z, dz, id]) <;> ring
  have hzb : ∀ x t, t ∈ Set.Icc 0 T → z t x ≤ Real.exp (K*T) := by
    intro x t ht
    have hw : u t x-v t x ≤ 1 := by linarith [(hur x t ht).2, (hvr x t ht).1]
    have he := mul_le_mul_of_nonneg_left hw (Real.exp_pos (K*t)).le
    have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK)
    dsimp [z]
    linarith
  have hstep : ∀ B : ℝ → ℝ, (∀ t ∈ Set.Icc 0 T, 0 ≤ B t) →
      (∀ x t, t ∈ Set.Icc 0 T → z t x ≤ B t) →
      ∀ x, ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → dz t x ≤ M*B t := by
    intro B hB hz x
    filter_upwards [hu x, hv x] with t htu htv ht
    have he : 0 < Real.exp (K*t) := Real.exp_pos _
    have hdiff : ∀ y, u t y-v t y ≤ B t/Real.exp (K*t) := by
      intro y
      apply (le_div_iff₀ he).mpr
      simpa only [z, mul_comm] using hz y t ht
    have hr := cooperative_residual_bound ha.1 ha.2 hd (div_nonneg (hB t ht) he.le)
      (fun y => hur y t ht) (fun y => hvr y t ht) hdiff x
    have hle : du t x-dv t x+K*(u t x-v t x) ≤ M*(B t/Real.exp (K*t)) := by
      dsimp [K,M]
      linarith [(htu ht).2, (htv ht).2]
    have hm := mul_le_mul_of_nonneg_left hle he.le
    have hid : Real.exp (K*t)*(M*(B t/Real.exp (K*t)))=M*B t := by field_simp
    exact hm.trans_eq hid
  have hz := ac_iterated_comparison_zero (Real.exp_pos (K*T)).le hM hT hzac hzd
    (by intro x; simpa [z] using sub_nonpos.mpr (hini x)) hzb hstep
  intro x t ht
  by_contra h
  have hp := mul_pos (Real.exp_pos (K*t)) (sub_pos.mpr (lt_of_not_ge h))
  exact (not_lt_of_ge (hz x t ht)) hp

theorem locally_lipschitz_junction_comparison {a d T : ℝ} {u v du dv : ℝ → Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (hT : 0 ≤ T)
    (hul : ∀ x, LocallyLipschitzOn (Set.Icc 0 T) (fun t => u t x))
    (hvl : ∀ x, LocallyLipschitzOn (Set.Icc 0 T) (fun t => v t x))
    (hu : ∀ x, ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
      HasDerivAt (fun s => u s x) (du t x) t ∧ du t x ≤ residual a d (u t) x)
    (hv : ∀ x, ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
      HasDerivAt (fun s => v s x) (dv t x) t ∧ residual a d (v t) x ≤ dv t x)
    (hur : ∀ x t, t ∈ Set.Icc 0 T → 0 ≤ u t x ∧ u t x ≤ 1)
    (hvr : ∀ x t, t ∈ Set.Icc 0 T → 0 ≤ v t x ∧ v t x ≤ 1)
    (hini : ∀ x, u 0 x ≤ v 0 x) :
    ∀ x t, t ∈ Set.Icc 0 T → u t x ≤ v t x := by
  apply ac_junction_comparison ha hd hT
    (fun x => locally_lipschitz_interval_ac (by simpa [Set.uIcc_of_le hT] using hul x))
    (fun x => locally_lipschitz_interval_ac (by simpa [Set.uIcc_of_le hT] using hvl x))
    hu hv hur hvr hini

end
end Pinning.Lattice
