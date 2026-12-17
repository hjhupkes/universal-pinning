import Pinning.IteratedComparison
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit false
open MeasureTheory
namespace Pinning.Lattice
noncomputable section

theorem locally_lipschitz_interval_ac {a b : ℝ} {u : ℝ → ℝ}
    (hu : LocallyLipschitzOn (Set.uIcc a b) u) :
    AbsolutelyContinuousOnInterval u a b := by
  obtain ⟨K,hK⟩ := hu.exists_lipschitzOnWith_of_compact isCompact_uIcc
  exact hK.absolutelyContinuousOnInterval

/-- Absolute continuity is used through the actual fundamental theorem of
    calculus. A derivative sign merely almost everywhere is sufficient. -/
theorem ac_antitone_of_ae_derivative {a b : ℝ} {u du : ℝ → ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hd : ∀ᵐ t ∂volume, t ∈ Set.uIcc a b → HasDerivAt u (du t) t ∧ du t ≤ 0) :
    AntitoneOn u (Set.uIcc a b) := by
  intro s hs t ht hst
  have hsub : Set.uIcc s t ⊆ Set.uIcc a b :=
    Set.uIcc_subset_uIcc hs ht
  have hac := hu.mono hsub
  have hsign : ∀ᵐ r ∂volume.restrict (Set.Icc s t), deriv u r ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hd] with r hr hrst
    have h := hr (hsub (by simpa [Set.uIcc_of_le hst] using hrst))
    simpa only [h.1.deriv] using h.2
  have hint := intervalIntegral.integral_mono_ae_restrict hst hac.intervalIntegrable_deriv
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume s t) hsign
  rw [hac.integral_deriv_eq_sub] at hint
  simp only [intervalIntegral.integral_zero] at hint
  linarith

theorem seriesBound_ac (C M : ℝ) (n : ℕ) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (seriesBound C M n) a b := by
  have h : ContDiff ℝ 1 (seriesBound C M n) :=
    contDiff_const.mul (contDiff_id.pow n)
  exact h.contDiffOn.absolutelyContinuousOnInterval

/-- Factorial comparison for absolutely continuous coordinates. No common
    exceptional set, or common temporal Lipschitz constant, is required. -/
theorem ac_iterated_comparison_zero {ι : Type*} {z dz : ℝ → ι → ℝ} {C M T : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hac : ∀ x, AbsolutelyContinuousOnInterval (fun t => z t x) 0 T)
    (hder : ∀ x, ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
      HasDerivAt (fun s => z s x) (dz t x) t)
    (hini : ∀ x, z 0 x ≤ 0)
    (hbound : ∀ x t, t ∈ Set.Icc 0 T → z t x ≤ C)
    (hstep : ∀ B : ℝ → ℝ, (∀ t ∈ Set.Icc 0 T, 0 ≤ B t) →
      (∀ x t, t ∈ Set.Icc 0 T → z t x ≤ B t) →
      ∀ x, ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → dz t x ≤ M*B t) :
    ∀ x t, t ∈ Set.Icc 0 T → z t x ≤ 0 := by
  have hiter : ∀ n x t, t ∈ Set.Icc 0 T → z t x ≤ seriesBound C M n t := by
    intro n
    induction n with
    | zero => simpa [seriesBound] using hbound
    | succ n ih =>
      have hp : ∀ t ∈ Set.Icc 0 T, 0 ≤ seriesBound C M n t := by
        intro t ht
        exact mul_nonneg (div_nonneg (mul_nonneg hC (pow_nonneg hM n)) (by positivity))
          (pow_nonneg ht.1 n)
      intro x t ht
      have hanti : AntitoneOn (fun s => z s x-seriesBound C M (n+1) s) (Set.uIcc 0 T) := by
        apply ac_antitone_of_ae_derivative ((hac x).sub (seriesBound_ac C M (n+1) 0 T))
          (du := fun s => dz s x-M*seriesBound C M n s)
        filter_upwards [hder x, hstep (seriesBound C M n) hp ih x] with s hs₁ hs₂ hs
        rw [Set.uIcc_of_le hT] at hs
        exact ⟨(hs₁ hs).sub (seriesBound_derivative C M n s), sub_nonpos.mpr (hs₂ hs)⟩
      have hi := hanti (by simpa [Set.uIcc_of_le hT] using (show (0:ℝ) ∈ Set.Icc 0 T from ⟨le_rfl,hT⟩))
        (by simpa [Set.uIcc_of_le hT] using ht) ht.1
      have hz : seriesBound C M (n+1) 0=0 := by simp [seriesBound]
      dsimp only at hi
      rw [hz, sub_zero] at hi
      linarith [hini x]
  intro x t ht
  exact ge_of_tendsto (seriesBound_tendsto C M t)
    (Filter.Eventually.of_forall (fun n => hiter n x t ht))

end
end Pinning.Lattice
