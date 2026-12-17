import Pinning.LatticeHilbertOperator
import Mathlib.Analysis.Normed.Operator.Compact.Basic

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def latticeDiagonal (c : ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ k, |c k| ≤ C) :
    LatticeL2 →L[ℝ] LatticeL2 :=
  lp.mapCLM 2 (fun k => (c k) • ContinuousLinearMap.id ℝ ℝ) hC (fun k => by
    simpa only [norm_smul,ContinuousLinearMap.norm_id,Real.norm_eq_abs,mul_one] using hc k)

theorem lattice_diagonal_apply (c : ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ k, |c k| ≤ C)
    (x : LatticeL2) (k : ℤ) : latticeDiagonal c hC hc x k=c k*x k := rfl

def finiteLatticeDiagonal (c : ℤ → ℝ) (F : Finset ℤ) : LatticeL2 →L[ℝ] LatticeL2 :=
  ∑ k ∈ F, (c k) • ((lp.singleContinuousLinearMap ℝ (fun _ : ℤ => ℝ) 2 k).comp
    (lp.evalCLM ℝ (fun _ : ℤ => ℝ) 2 k))

theorem finite_lattice_diagonal_apply (c : ℤ → ℝ) (F : Finset ℤ) (x : LatticeL2) (k : ℤ) :
    finiteLatticeDiagonal c F x k=if k∈F then c k*x k else 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [finiteLatticeDiagonal]
  | @insert i F hi ih =>
      rw [finiteLatticeDiagonal,Finset.sum_insert hi]
      change c i*((Pi.single i (x i) : ℤ → ℝ) k)+finiteLatticeDiagonal c F x k = _
      rw [ih]
      by_cases hki : k=i
      · subst k; simp [hi]
      · simp [hki]

theorem finite_lattice_diagonal_compact (c : ℤ → ℝ) (F : Finset ℤ) :
    IsCompactOperator (finiteLatticeDiagonal c F) := by
  classical
  apply (compactOperator (RingHom.id ℝ) LatticeL2 LatticeL2).sum_mem
  intro k hk
  have h := isCompactOperator_of_locallyCompactSpace_dom (lp.evalCLM ℝ (fun _ : ℤ => ℝ) 2 k)
  exact (h.clm_comp (lp.singleContinuousLinearMap ℝ (fun _ : ℤ => ℝ) 2 k)).smul (c k)

/-- The norm error is bounded by the exact coefficient tail supremum. -/
theorem lattice_diagonal_finite_error (c : ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ k, |c k| ≤ C)
    (F : Finset ℤ) {ε : ℝ} (hε : 0 ≤ ε) (htail : ∀ k ∉ F, |c k| ≤ ε) :
    ‖latticeDiagonal c hC hc-finiteLatticeDiagonal c F‖ ≤ ε := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro x
  have hn : ‖(latticeDiagonal c hC hc-finiteLatticeDiagonal c F) x‖ ≤ ‖ε • x‖ := by
    apply lp.norm_mono (by norm_num : (2:ENNReal) ≠ 0)
    intro k
    change |latticeDiagonal c hC hc x k-finiteLatticeDiagonal c F x k| ≤ |ε*x k|
    rw [lattice_diagonal_apply,finite_lattice_diagonal_apply]
    by_cases hk : k∈F
    · simp only [ite_eq_left hk,sub_self,abs_zero]
      positivity
    · simp only [ite_eq_right hk,sub_zero,abs_mul,abs_of_nonneg hε]
      exact mul_le_mul_of_nonneg_right (htail k hk) (abs_nonneg _)
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hε] using hn

theorem lattice_diagonal_finite_approximation (c : ℤ → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hc : ∀ k, |c k| ≤ C)
    (hzero : Filter.Tendsto c Filter.cofinite (nhds 0)) :
    Filter.Tendsto (finiteLatticeDiagonal c) Filter.atTop (nhds (latticeDiagonal c hC hc)) := by
  classical
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have he : ∀ᶠ k in Filter.cofinite, |c k| < ε/2 := by
    simpa only [Real.dist_eq,sub_zero] using
      (Metric.tendsto_nhds.mp hzero) (ε/2) (by positivity)
  have hbad : Set.Finite {k : ℤ | ¬ |c k| < ε/2} := Filter.eventually_cofinite.mp he
  refine ⟨hbad.toFinset,fun F hF => ?_⟩
  have hb : ∀ k ∉ F, |c k| ≤ ε/2 := by
    intro k hk
    have hnot : k ∉ hbad.toFinset := fun hi => hk (hF hi)
    have hlt : |c k| < ε/2 := by simpa only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq,not_not] using hnot
    exact hlt.le
  rw [dist_eq_norm,norm_sub_rev]
  exact (lattice_diagonal_finite_error c hC hc F (by positivity) hb).trans_lt (by linarith)

/-- A bounded real lattice multiplier tending to zero off finite sets is
    compact, by norm approximation with explicitly compact finite sums. -/
theorem lattice_diagonal_compact (c : ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ k, |c k| ≤ C)
    (hzero : Filter.Tendsto c Filter.cofinite (nhds 0)) :
    IsCompactOperator (latticeDiagonal c hC hc) := by
  exact isCompactOperator_of_tendsto (lattice_diagonal_finite_approximation c hC hc hzero)
    (Filter.Eventually.of_forall (finite_lattice_diagonal_compact c))

end
end Pinning.Lattice
