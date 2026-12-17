import Pinning.Steep
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.LocalExtr.Basic

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def steepMargin (a d A : ℝ) : ℝ := sInf (steepPoly a d A '' Set.Icc 0 A)

/-- The actual minimum in the manuscript is attained on the full interval;
    no sampled optimization or unproved infimum attainment is imported. -/
theorem steepMargin_attained {a d A : ℝ} (hA : 0 ≤ A) :
    ∃ q ∈ Set.Icc 0 A, steepMargin a d A=steepPoly a d A q ∧
      ∀ u ∈ Set.Icc 0 A, steepMargin a d A ≤ steepPoly a d A u := by
  have hcont : ContinuousOn (steepPoly a d A) (Set.Icc 0 A) := by
    unfold steepPoly; fun_prop
  obtain ⟨q,hq,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,le_rfl,hA⟩ hcont
  have hleast : IsLeast (steepPoly a d A '' Set.Icc 0 A) (steepPoly a d A q) := by
    refine ⟨⟨q,hq,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hmin hu
  have heq : steepMargin a d A=steepPoly a d A q := hleast.csInf_eq
  exact ⟨q,hq,heq,fun u hu => heq.trans_le (hmin hu)⟩

theorem steepMargin_positive_iff {a d A : ℝ} (hA : 0 ≤ A) :
    0 < steepMargin a d A ↔ ∀ q ∈ Set.Icc 0 A, 0 < steepPoly a d A q := by
  obtain ⟨q,hq,heq,hbound⟩ := steepMargin_attained (a := a) (d := d) hA
  constructor
  · intro h u hu; exact h.trans_le (hbound u hu)
  · intro h; rw [heq]; exact h q hq

theorem steepMargin_bound {a d A : ℝ} (hA : 0 ≤ A) :
    ∀ q ∈ Set.Icc 0 A, steepMargin a d A ≤ steepPoly a d A q :=
  (steepMargin_attained (a := a) (d := d) hA).choose_spec.2.2

theorem steepPoly_derivative (a d A q : ℝ) :
    HasDerivAt (steepPoly a d A) (-3*q^2+2*(1+a)*q-(a+3*d)) q := by
  convert ((((hasDerivAt_id q).pow 3).neg.add
    (((hasDerivAt_id q).pow 2).const_mul (1+a))).sub
    ((hasDerivAt_id q).const_mul (a+3*d))).add_const (d*A) using 1 <;>
    (try funext s) <;> (try dsimp [steepPoly,id]) <;> ring

/-- The displayed roots, including the discriminant condition; there are no
    unlisted real critical points when the discriminant is negative. -/
theorem steep_critical_points (a d q : ℝ) :
    -3*q^2+2*(1+a)*q-(a+3*d)=0 ↔
      0 ≤ (1+a)^2-3*(a+3*d) ∧
      (q=(1+a+Real.sqrt ((1+a)^2-3*(a+3*d)))/3 ∨
        q=(1+a-Real.sqrt ((1+a)^2-3*(a+3*d)))/3) := by
  constructor
  · intro h
    have hsq : (3*q-(1+a))^2=(1+a)^2-3*(a+3*d) := by nlinarith
    have hD : 0 ≤ (1+a)^2-3*(a+3*d) := by rw [← hsq]; positivity
    have hs := Real.sq_sqrt hD
    have heq : (3*q-(1+a))^2=(Real.sqrt ((1+a)^2-3*(a+3*d)))^2 := hsq.trans hs.symm
    refine ⟨hD,?_⟩
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp heq with hp | hm
    · left; linarith
    · right; linarith
  · rintro ⟨hD,hp | hm⟩
    · have hs := Real.sq_sqrt hD
      have hq : 3*q=1+a+Real.sqrt ((1+a)^2-3*(a+3*d)) := by linarith
      have heq : 3*q-(1+a)=Real.sqrt ((1+a)^2-3*(a+3*d)) := by linarith
      have heq₂ := congrArg (fun z : ℝ => z^2) heq
      nlinarith
    · have hs := Real.sq_sqrt hD
      have hq : 3*q=1+a-Real.sqrt ((1+a)^2-3*(a+3*d)) := by linarith
      have heq : 3*q-(1+a)= -Real.sqrt ((1+a)^2-3*(a+3*d)) := by linarith
      have heq₂ := congrArg (fun z : ℝ => z^2) heq
      nlinarith

/-- Endpoint and interior-critical tests suffice for the actual attained
    minimum. This verifies the finite minimization argument in Section 6.1. -/
theorem steepMargin_positive_of_candidates {a d A : ℝ} (hA : 0 < A)
    (hzero : 0 < steepPoly a d A 0) (htop : 0 < steepPoly a d A A)
    (hcritical : ∀ q ∈ Set.Ioo 0 A,
      -3*q^2+2*(1+a)*q-(a+3*d)=0 → 0 < steepPoly a d A q) :
    0 < steepMargin a d A := by
  obtain ⟨q,hq,hmin⟩ := isCompact_Icc.exists_isMinOn
    (s := Set.Icc 0 A) ⟨0,le_rfl,hA.le⟩ (by unfold steepPoly; fun_prop :
      ContinuousOn (steepPoly a d A) (Set.Icc 0 A))
  have hqpos : 0 < steepPoly a d A q := by
    rcases eq_or_lt_of_le hq.1 with heq | hq₀
    · simpa only [← heq] using hzero
    rcases eq_or_lt_of_le hq.2 with heq | hq₁
    · simpa only [heq] using htop
    exact hcritical q ⟨hq₀,hq₁⟩
      ((hmin.isLocalMin (Icc_mem_nhds hq₀ hq₁)).hasDerivAt_eq_zero (steepPoly_derivative a d A q))
  apply (steepMargin_positive_iff hA.le).mpr
  intro u hu
  exact hqpos.trans_le (hmin hu)

end
end Pinning.Lattice
