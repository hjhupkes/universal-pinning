import Pinning.BalancedHessian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Tactic.Abel

set_option autoImplicit false
noncomputable section
namespace Pinning.Lattice

/-- Lax--Milgram applied to the bilinear form of the supplied operator,
    with equality to the supplied operator checked by all inner products. -/
theorem coercive_hilbert_operator_invertible {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H) {c : ℝ}
    (hc : 0 < c) (hbound : ∀ x, c*‖x‖^2 ≤ inner ℝ (T x) x) : T.IsInvertible := by
  let B : H →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ).comp T
  have hco : IsCoercive B := by
    refine ⟨c,hc,fun x => ?_⟩
    change c*‖x‖*‖x‖ ≤ inner ℝ (T x) x
    nlinarith [hbound x]
  let e : H ≃L[ℝ] H := hco.continuousLinearEquivOfBilin
  have he : e.toContinuousLinearMap=T := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    exact hco.continuousLinearEquivOfBilin_apply x y
  exact ⟨e,he⟩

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

theorem finite_lattice_diagonal_finite_range (c : ℤ → ℝ) (F : Finset ℤ) :
    (finiteLatticeDiagonal c F).toLinearMap.HasFiniteRange := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [finiteLatticeDiagonal]
  | @insert i F hi ih =>
      rw [finiteLatticeDiagonal,Finset.sum_insert hi]
      change ((c i) • ((lp.singleContinuousLinearMap ℝ (fun _ : ℤ => ℝ) 2 i).toLinearMap.comp
        (lp.evalCLM ℝ (fun _ : ℤ => ℝ) 2 i).toLinearMap)+
          (finiteLatticeDiagonal c F).toLinearMap).HasFiniteRange
      have h := (LinearMap.HasFiniteRange.of_finite_dom (f:=
        (lp.singleContinuousLinearMap ℝ (fun _ : ℤ => ℝ) 2 i).toLinearMap)).comp_right
          (lp.evalCLM ℝ (fun _ : ℤ => ℝ) 2 i).toLinearMap
      exact (h.smul (c i)).add ih

theorem balanced_base_quadratic_pairing (d : ℝ) (x : LatticeL2) :
    inner ℝ x (balancedBaseOperator d x)=d*‖latticeShift 1 x-x‖^2+(1/2)*‖x‖^2 := by
  have hnorm : ‖latticeShift 1 x‖=‖x‖ := lattice_shift_norm 1 x
  have hadj : inner ℝ x (latticeShift (-1) x)=inner ℝ x (latticeShift 1 x) := by
    rw [← lattice_shift_inner (1:ℤ) x x]
    exact real_inner_comm _ _
  change inner ℝ x (d • ((2:ℝ) • x-latticeShift (-1) x-latticeShift 1 x)+(1/2:ℝ) • x)=_
  simp only [inner_add_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hadj]
  rw [norm_sub_sq_real,hnorm,real_inner_comm x (latticeShift 1 x)]
  ring

theorem balanced_base_coercive {d : ℝ} (hd : 0 ≤ d) (x : LatticeL2) :
    (1/2)*‖x‖^2 ≤ inner ℝ (balancedBaseOperator d x) x := by
  rw [real_inner_comm x,balanced_base_quadratic_pairing]
  have h : 0 ≤ d*‖latticeShift 1 x-x‖^2 := by positivity
  linarith

/-- The explicit finite-tail cutoff reduces Fredholmness to a coercive
    invertible operator plus an actual finite-rank diagonal map. -/
theorem balanced_hessian_fredholm {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s)) :
    (balancedHessianOperator d s hs).IsFredholm := by
  let c : ℤ → ℝ := balancedPerturbationCoefficient s
  let D := latticeDiagonal c (show (0:ℝ)≤1 by norm_num) (balanced_perturbation_coefficient_bound hs)
  have hnear : ∀ᶠ F : Finset ℤ in Filter.atTop, ‖finiteLatticeDiagonal c F-D‖ < 1/4 := by
    have hlim := lattice_diagonal_finite_approximation c (by norm_num)
      (balanced_perturbation_coefficient_bound hs) (balanced_perturbation_coefficient_zero hd hsum)
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hlim) (1/4) (by norm_num)
  obtain ⟨F,hF⟩ := hnear.exists
  let K := finiteLatticeDiagonal c F
  let R := D-K
  have hR : ‖R‖ ≤ 1/4 := by dsimp [R,K]; rw [norm_sub_rev]; exact hF.le
  let T := balancedBaseOperator d+R
  have hco : ∀ x : LatticeL2, (1/4)*‖x‖^2 ≤ inner ℝ (T x) x := by
    intro x
    have hinner : |inner ℝ (R x) x| ≤ (1/4)*‖x‖^2 := by
      have h1 : |inner ℝ (R x) x| ≤ ‖R x‖*‖x‖ := by
        simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) (R x) x
      have h2 := R.le_of_opNorm_le hR x
      have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg x)
      nlinarith
    have hb := balanced_base_coercive hd x
    have hl := (abs_le.mp hinner).1
    change (1/4)*‖x‖^2 ≤ inner ℝ (balancedBaseOperator d x+R x) x
    rw [inner_add_left]
    linarith
  have hT : T.IsInvertible := coercive_hilbert_operator_invertible T (by norm_num) hco
  have he : balancedHessianOperator d s hs=T+K := by
    dsimp [T,R,D,K,c]
    rw [← balanced_hessian_perturbation_identity d s hs]
    abel
  rw [he]
  exact hT.isFredholm.add_hasFiniteRange (finite_lattice_diagonal_finite_range c F)

theorem balanced_hessian_closed_range {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s)) :
    IsClosed ((balancedHessianOperator d s hs).range : Set LatticeL2) :=
  (balanced_hessian_fredholm hd hs hsum).isClosed_range

theorem balanced_hessian_range_eq_orthogonal_kernel {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s)) :
    (balancedHessianOperator d s hs).range=(balancedHessianOperator d s hs).kerᗮ := by
  have he := (balancedHessianOperator d s hs).orthogonal_ker
  have hself := ContinuousLinearMap.isSelfAdjoint_iff'.mp (balanced_hessian_self_adjoint d s hs)
  rw [hself,(balanced_hessian_closed_range hd hs hsum).submodule_topologicalClosure_eq] at he
  exact he.symm

/-- If the range is the orthogonal complement of the kernel, the actual
    restriction is a continuous linear equivalence. Its inverse is bounded. -/
theorem hilbert_orthogonal_restriction_inverse {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H)
    (hrange : T.range=T.kerᗮ) :
    ∃ e : T.kerᗮ ≃L[ℝ] T.kerᗮ, ∀ x : T.kerᗮ, (e x:H)=T (x:H) := by
  let N := T.ker
  let K := Nᗮ
  have hmem : ∀ x, T x ∈ K := by
    intro x
    change T x ∈ T.kerᗮ
    rw [← hrange]
    exact ⟨x,rfl⟩
  let R : K →L[ℝ] K := (T.codRestrict K hmem).domRestrict K
  have hinj : Function.Injective R := by
    intro x y heq
    have hxy : T (x:H)=T (y:H) := congrArg Subtype.val heq
    have hn : (x:H)-(y:H) ∈ N := by
      change T ((x:H)-(y:H))=0
      rw [map_sub,hxy,sub_self]
    have hk : (x:H)-(y:H) ∈ K := K.sub_mem x.property y.property
    have hz : (x:H)-(y:H)=0 := N.isCompl_orthogonal.disjoint.le_bot ⟨hn,hk⟩
    exact Subtype.ext (sub_eq_zero.mp hz)
  have hsurj : Function.Surjective R := by
    intro y
    have hy : (y:H) ∈ T.range := by rw [hrange]; exact y.property
    obtain ⟨x,hx⟩ := hy
    change T x=(y:H) at hx
    obtain ⟨n,hn,z,hz,hxz⟩ := N.exists_add_mem_mem_orthogonal x
    have hzero : T n=0 := hn
    refine ⟨⟨z,hz⟩,?_⟩
    apply Subtype.ext
    change T z=(y:H)
    calc
      T z=T n+T z := by rw [hzero,zero_add]
      _=T (n+z) := (T.map_add n z).symm
      _=T x := congrArg T hxz.symm
      _=(y:H) := hx
  let e := ContinuousLinearEquiv.ofBijective R (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)
  exact ⟨e,fun _ => rfl⟩

theorem balanced_hessian_orthogonal_inverse {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s)) :
    ∃ e : (balancedHessianOperator d s hs).kerᗮ ≃L[ℝ] (balancedHessianOperator d s hs).kerᗮ,
      ∀ x : (balancedHessianOperator d s hs).kerᗮ,
        (e x:LatticeL2)=balancedHessianOperator d s hs (x:LatticeL2) :=
  hilbert_orthogonal_restriction_inverse _ (balanced_hessian_range_eq_orthogonal_kernel hd hs hsum)

end Pinning.Lattice
