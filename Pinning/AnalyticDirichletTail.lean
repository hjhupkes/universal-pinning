import Pinning.DirichletHilbertSpace
import Pinning.NondegenerateLatticeBranch

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def zeroActionBackground : RelativeActionBackground where
  profile := fun _ => 0
  range := fun _ => by norm_num
  jumps := 0
  jumps_value := fun _ => by change (0:ℝ)=0-0; ring
  reaction := 0
  reaction_value := fun _ => by change (0:ℝ)=f (1/2) 0; norm_num [f]
  weights := 0
  weights_value := fun _ => by change (0:ℝ)=weight 0; norm_num [weight]

theorem zero_background_hessian (d : ℝ) :
    balancedHessianOperator d zeroActionBackground.profile zeroActionBackground.range=
      balancedBaseOperator d := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  funext k
  rw [balanced_hessian_operator_apply,balanced_base_operator_apply]
  dsimp [linearizedLine,zeroActionBackground,f']
  ring

def dirichletProfile (α : ℝ) (w : positiveLattice) : LatticeL2 :=
  lp.single 2 (0:ℤ) α+(w:LatticeL2)

theorem dirichlet_profile_boundary (α : ℝ) (w : positiveLattice) :
    dirichletProfile α w 0=α := by
  change (Pi.single (0:ℤ) α : ℤ → ℝ) 0+(w:LatticeL2) 0=α
  rw [Pi.single_eq_same,w.property 0 le_rfl,add_zero]

def dirichletEquation (d : ℝ) (p : ℝ × positiveLattice) : positiveLattice :=
  positiveLattice.orthogonalProjectionOnto
    (relativeGradient d zeroActionBackground (dirichletProfile p.1 p.2) (1/2))

theorem dirichlet_equation_stationary_iff (d α : ℝ) (w : positiveLattice) :
    dirichletEquation d (α,w)=0 ↔
      ∀ k : ℤ, 0 < k → lineResidual (1/2) d (dirichletProfile α w) k=0 := by
  unfold dirichletEquation
  rw [positive_projection_zero_iff]
  simp only [relative_gradient_apply,zeroActionBackground,zero_add,neg_eq_zero]

theorem dirichlet_equation_analytic (d : ℝ) (p : ℝ × positiveLattice) :
    AnalyticAt ℝ (dirichletEquation d) p := by
  have hsingle : AnalyticAt ℝ
      (fun q : ℝ × positiveLattice => (lp.single 2 (0:ℤ) q.1 : LatticeL2)) p :=
    AnalyticAt.comp (x:=p) (f:=fun q : ℝ × positiveLattice => q.1)
      ((lp.singleContinuousLinearMap ℝ (fun _ : ℤ => ℝ) 2 0).analyticAt p.1)
      analyticAt_fst
  have hw : AnalyticAt ℝ (fun q : ℝ × positiveLattice => (q.2:LatticeL2)) p :=
    AnalyticAt.comp (x:=p) (f:=fun q : ℝ × positiveLattice => q.2)
      (positiveLattice.subtypeL.analyticAt p.2) analyticAt_snd
  have hp : AnalyticAt ℝ (fun q : ℝ × positiveLattice => dirichletProfile q.1 q.2) p :=
    hsingle.add hw
  have hg : AnalyticAt ℝ (fun q : ℝ × positiveLattice =>
      relativeGradient d zeroActionBackground (dirichletProfile q.1 q.2) (1/2)) p :=
    AnalyticAt.comp (x:=p)
      (f:=fun q : ℝ × positiveLattice => (dirichletProfile q.1 q.2,(1/2:ℝ)))
      (relative_gradient_joint_analytic d zeroActionBackground
        (dirichletProfile p.1 p.2,1/2)) (hp.prod analyticAt_const)
  exact AnalyticAt.comp (x:=p)
    (f:=fun q : ℝ × positiveLattice =>
      relativeGradient d zeroActionBackground (dirichletProfile q.1 q.2) (1/2))
    (positiveLattice.orthogonalProjectionOnto.analyticAt _) hg

theorem dirichlet_equation_derivative_zero (d : ℝ) :
    HasFDerivAt (fun w : positiveLattice => dirichletEquation d (0,w))
      (dirichletBaseOperator d) 0 := by
  have hg := relative_gradient_hasFDerivAt_balance d zeroActionBackground
  rw [zero_background_hessian] at hg
  have h := (positiveLattice.orthogonalProjectionOnto.hasFDerivAt
      (x:=relativeGradient d zeroActionBackground 0 (1/2))).comp (0:positiveLattice)
    (hg.comp (0:positiveLattice) (positiveLattice.subtypeL.hasFDerivAt (x:=0)))
  convert h using 1
  · funext w
    simp only [dirichletEquation,dirichletProfile,lp.single_zero,zero_add]
    rfl
  · rfl

/-- Construction and local uniqueness of actual square-summable stationary
    cubic tails. No stable curve or decay assumption on a supplied solution
    is imported; the unknown is the complete positive half-line. -/
theorem analytic_balanced_dirichlet_tail {d : ℝ} (hd : 0 ≤ d) :
    ∃ W : ℝ → positiveLattice, AnalyticAt ℝ W 0 ∧ W 0=0 ∧
      (∀ᶠ α in nhds (0:ℝ), ∀ k : ℤ, 0 < k →
        lineResidual (1/2) d (dirichletProfile α (W α)) k=0) ∧
      (∀ᶠ p : ℝ × positiveLattice in nhds ((0:ℝ),(0:positiveLattice)),
        (∀ k : ℤ, 0 < k → lineResidual (1/2) d (dirichletProfile p.1 p.2) k=0)
          ↔ W p.1=p.2) ∧
      ∀ α : ℝ, dirichletProfile α (W α) 0=α ∧
        Filter.Tendsto (dirichletProfile α (W α)) Filter.atTop (nhds 0) := by
  obtain ⟨e,he⟩ := dirichlet_base_invertible hd
  have hder : HasFDerivAt (fun w : positiveLattice => dirichletEquation d (0,w))
      (e : positiveLattice →L[ℝ] positiveLattice) 0 := by
    rw [he]
    exact dirichlet_equation_derivative_zero d
  obtain ⟨W,hWa,hW0,hWe,hWu⟩ :=
    analytic_implicit_branch (dirichlet_equation_analytic d (0,0)) e hder
  have hz : dirichletEquation d (0,0)=0 := by
    unfold dirichletEquation dirichletProfile
    simp only [lp.single_zero,Submodule.coe_zero,add_zero]
    rw [relative_gradient_zero_of_stationary d zeroActionBackground
      (by intro k; norm_num [lineResidual,ray,zeroActionBackground,f]),map_zero]
  rw [hz] at hWe hWu
  refine ⟨W,hWa,hW0,?_,?_,fun α => ?_⟩
  · filter_upwards [hWe] with α hα
    exact (dirichlet_equation_stationary_iff d α (W α)).mp hα
  · filter_upwards [hWu] with p hp
    exact (dirichlet_equation_stationary_iff d p.1 p.2).symm.trans hp
  · exact ⟨dirichlet_profile_boundary α (W α),
      (real_l2_sequence_tendsto_cofinite_zero
        (lp.memℓp (dirichletProfile α (W α)))).mono_left Filter.atTop_le_cofinite⟩

end
end Pinning.Lattice
