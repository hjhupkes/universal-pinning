import Pinning.NondegenerateLatticeBranch
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Normalize

set_option autoImplicit false
noncomputable section
namespace Pinning.Lattice

/-- Analytic Lyapunov--Schmidt solution of the projected cubic
    gradient equation on the orthogonal complement of its kernel. -/
theorem balanced_projected_analytic_reduction {d : ℝ} (hd : 0 < d)
    {s : ℤ → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hsum : Summable (balancedActionTerm d s))
    (hstat : ∀ k, lineResidual (1/2) d s k=0) :
    let N := (balancedHessianOperator d s hs).ker
    let K := Nᗮ
    ∃ z : N × ℝ → K, AnalyticAt ℝ z ((0:N),(1/2:ℝ)) ∧
      z (0,1/2)=0 ∧
      (∀ᶠ p in nhds ((0:N),(1/2:ℝ)),
        K.orthogonalProjectionOnto
          (relativeActionGradient hd s hs hsum ((p.1:LatticeL2)+(z p:LatticeL2)) p.2)=0) ∧
      (∀ᶠ q : (N × ℝ) × K in nhds (((0:N),(1/2:ℝ)),(0:K)),
        K.orthogonalProjectionOnto
          (relativeActionGradient hd s hs hsum ((q.1.1:LatticeL2)+(q.2:LatticeL2)) q.1.2)=0
          ↔ z q.1=q.2) := by
  let B := relativeActionBackground hd s hs hsum
  let A := balancedHessianOperator d s hs
  let N := A.ker
  let K := Nᗮ
  let p0 : N × ℝ := (0,1/2)
  let q0 : (N × ℝ) × K := (p0,0)
  let Q := K.orthogonalProjectionOnto
  obtain ⟨e,he⟩ := balanced_hessian_orthogonal_inverse hd.le hs hsum
  let F : (N × ℝ) × K → K := fun q =>
    Q (relativeGradient d B ((q.1.1:LatticeL2)+(q.2:LatticeL2)) q.1.2)
  have hnn : AnalyticAt ℝ (fun q : (N × ℝ) × K => q.1.1) q0 :=
    AnalyticAt.comp (x:=q0) (f:=fun q : (N × ℝ) × K => q.1)
      analyticAt_fst analyticAt_fst
  have hbb : AnalyticAt ℝ (fun q : (N × ℝ) × K => q.1.2) q0 :=
    AnalyticAt.comp (x:=q0) (f:=fun q : (N × ℝ) × K => q.1)
      analyticAt_snd analyticAt_fst
  have hn : AnalyticAt ℝ (fun q : (N × ℝ) × K => (q.1.1:LatticeL2)) q0 :=
    AnalyticAt.comp (x:=q0) (f:=fun q : (N × ℝ) × K => q.1.1)
      (N.subtypeL.analyticAt 0) hnn
  have hz : AnalyticAt ℝ (fun q : (N × ℝ) × K => (q.2:LatticeL2)) q0 :=
    AnalyticAt.comp (x:=q0) (f:=fun q : (N × ℝ) × K => q.2)
      (K.subtypeL.analyticAt 0) analyticAt_snd
  have hp : AnalyticAt ℝ
      (fun q : (N × ℝ) × K => ((q.1.1:LatticeL2)+(q.2:LatticeL2),q.1.2)) q0 :=
    (hn.add hz).prod hbb
  have hg : AnalyticAt ℝ (fun q : (N × ℝ) × K =>
      relativeGradient d B ((q.1.1:LatticeL2)+(q.2:LatticeL2)) q.1.2) q0 :=
    AnalyticAt.comp_of_eq (x:=q0)
      (f:=fun q : (N × ℝ) × K => ((q.1.1:LatticeL2)+(q.2:LatticeL2),q.1.2))
      (relative_gradient_joint_analytic d B (0,1/2)) hp
      (by simp only [q0,p0,Submodule.coe_zero,zero_add])
  have ha : AnalyticAt ℝ F (p0,0) :=
    AnalyticAt.comp (x:=q0)
      (f:=fun q : (N × ℝ) × K =>
        relativeGradient d B ((q.1.1:LatticeL2)+(q.2:LatticeL2)) q.1.2)
      (Q.analyticAt _) hg
  have hder := ((Q.hasFDerivAt (x:=relativeGradient d B 0 (1/2))).comp (0:K)
    ((relative_gradient_hasFDerivAt_balance d B).comp (0:K)
      (K.subtypeL.hasFDerivAt (x:=(0:K)))))
  have hmap : Q ∘L (A ∘L K.subtypeL)=(e : K →L[ℝ] K) := by
    apply ContinuousLinearMap.ext
    intro x
    change Q (A (x:LatticeL2))=e x
    rw [← he x]
    exact K.orthogonalProjectionOnto_mem_subspace_eq_self (e x)
  have hdF : HasFDerivAt (fun w : K => F (p0,w)) (e : K →L[ℝ] K) 0 := by
    convert hder using 1
    · funext w
      simp only [F,p0,Submodule.coe_zero,zero_add]
      rfl
    · exact hmap.symm
  obtain ⟨z,hza,hz0,heq,hunique⟩ := analytic_implicit_branch ha e hdF
  have hzero : F (p0,0)=0 := by
    dsimp only [F,p0]
    simp only [Submodule.coe_zero,zero_add]
    rw [relative_gradient_zero_of_stationary d B hstat,map_zero]
  rw [hzero] at heq hunique
  exact ⟨z,hza,hz0,heq,hunique⟩

theorem orthogonal_curve_derivative {ψ z' : LatticeL2} {z : ℝ → LatticeL2} {t : ℝ}
    (hz : HasDerivAt z z' t)
    (hperp : ∀ᶠ x in nhds t, inner ℝ ψ (z x)=0) : inner ℝ ψ z'=0 := by
  have hi := (innerSL ℝ ψ).hasFDerivAt.comp_hasDerivAt t hz
  have hc : HasDerivAt (fun x : ℝ => inner ℝ ψ (z x)) 0 t :=
    (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hperp
  exact hi.unique hc

/-- Chain rule for the relative action along solutions of the projected equation. -/
theorem reduced_relative_action_derivative (d b : ℝ) (B : RelativeActionBackground)
    {ψ z' : LatticeL2} {z : ℝ → LatticeL2} {t : ℝ}
    (hψ : ‖ψ‖=1) (hz : HasDerivAt z z' t)
    (hperp : ∀ᶠ x in nhds t, inner ℝ ψ (z x)=0)
    (hproj : relativeGradient d B (t • ψ+z t) b-
      (inner ℝ ψ (relativeGradient d B (t • ψ+z t) b)) • ψ=0) :
    HasDerivAt (fun x : ℝ => relativeAction d b B.profile (x • ψ+z x))
      (inner ℝ ψ (relativeGradient d B (t • ψ+z t) b)) t := by
  have horth := orthogonal_curve_derivative hz hperp
  have hG := sub_eq_zero.mp hproj
  let line : ℝ →L[ℝ] LatticeL2 := (ContinuousLinearMap.id ℝ ℝ).smulRight ψ
  have hline : HasDerivAt (fun x : ℝ => x • ψ) ψ t := by
    convert (line.hasDerivAt (x:=t)) using 1 <;> (try funext x) <;>
      simp [line, ContinuousLinearMap.smulRight_apply]
  have hcurve : HasDerivAt (fun x : ℝ => x • ψ+z x) (ψ+z') t := by
    exact hline.add hz
  have hc := (relative_action_hasFDerivAt d b B (t • ψ+z t)).comp_hasDerivAt_of_eq
    t hcurve rfl
  have hvalue : inner ℝ (relativeGradient d B (t • ψ+z t) b) (ψ+z')=
      inner ℝ ψ (relativeGradient d B (t • ψ+z t) b) := by
    calc
      _=inner ℝ ((inner ℝ ψ (relativeGradient d B (t • ψ+z t) b)) • ψ) (ψ+z') :=
        congrArg (fun G : LatticeL2 => inner ℝ G (ψ+z')) hG
      _= _ := by simp [inner_add_right,real_inner_smul_left,hψ,horth]
  exact hc.congr_deriv hvalue

/-- A critical point of the reduced action solves the stationary equation at every lattice site. -/
theorem reduced_relative_action_stationary {d : ℝ} (hd : 0 < d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s))
    (b : ℝ) {ψ z' : LatticeL2} {z : ℝ → LatticeL2} {t : ℝ}
    (hψ : ‖ψ‖=1) (hz : HasDerivAt z z' t)
    (hperp : ∀ᶠ x in nhds t, inner ℝ ψ (z x)=0)
    (hproj : relativeActionGradient hd s hs hsum (t • ψ+z t) b-
      (inner ℝ ψ (relativeActionGradient hd s hs hsum (t • ψ+z t) b)) • ψ=0)
    (hcritical : HasDerivAt (fun x : ℝ => relativeAction d b s (x • ψ+z x)) 0 t) :
    ∀ k, lineResidual b d (fun j => s j+(t • ψ+z t) j) k=0 := by
  let B := relativeActionBackground hd s hs hsum
  have hh := reduced_relative_action_derivative d b B hψ hz hperp hproj
  have hzscalar := hh.unique hcritical
  have hG := sub_eq_zero.mp hproj
  change relativeGradient d B (t • ψ+z t) b=
    (inner ℝ ψ (relativeGradient d B (t • ψ+z t) b)) • ψ at hG
  rw [hzscalar,zero_smul] at hG
  intro k
  have hval := congrArg (fun v : LatticeL2 => v k) hG
  change relativeGradient d B (t • ψ+z t) b k=0 at hval
  rw [relative_gradient_apply] at hval
  exact neg_eq_zero.mp hval

theorem nonzero_hessian_kernel_unit {d : ℝ} {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hn : (balancedHessianOperator d s hs).ker ≠ ⊥) :
    ∃ ψ : LatticeL2, ‖ψ‖=1 ∧ balancedHessianOperator d s hs ψ=0 := by
  obtain ⟨x,hx,hx0⟩ := (Submodule.ne_bot_iff _).mp hn
  refine ⟨NormedSpace.normalize x,NormedSpace.norm_normalize hx0,?_⟩
  change balancedHessianOperator d s hs (‖x‖⁻¹ • x)=0
  rw [map_smul,show balancedHessianOperator d s hs x=0 from hx,smul_zero]

theorem hessian_projection_zero_unit {d : ℝ} (hd : 0 < d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) {ψ x : LatticeL2}
    (hψ : ‖ψ‖=1) (hψker : balancedHessianOperator d s hs ψ=0)
    (hQ : (balancedHessianOperator d s hs).kerᗮ.orthogonalProjectionOnto x=0) :
    x-(inner ℝ ψ x) • ψ=0 := by
  have hx : x ∈ (balancedHessianOperator d s hs).ker := by
    simpa only [Submodule.orthogonal_orthogonal] using
      (Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hQ)
  have hψ0 : ψ ≠ 0 := by intro hh; rw [hh,norm_zero] at hψ; norm_num at hψ
  obtain ⟨c,hc⟩ := balanced_hessian_kernel_proportional hd.ne' s hs hψker hx hψ0
  rw [hc]
  simp [real_inner_smul_right,hψ]

/-- Express the reduction in the scalar coordinate along a unit kernel vector. -/
theorem balanced_scalar_analytic_reduction {d : ℝ} (hd : 0 < d)
    {s : ℤ → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hsum : Summable (balancedActionTerm d s))
    (hstat : ∀ k, lineResidual (1/2) d s k=0)
    (hn : (balancedHessianOperator d s hs).ker ≠ ⊥) :
    ∃ (ψ : LatticeL2) (z : ℝ × ℝ → LatticeL2), ‖ψ‖=1 ∧
      balancedHessianOperator d s hs ψ=0 ∧ AnalyticAt ℝ z (0,1/2) ∧
      z (0,1/2)=0 ∧ (∀ p, inner ℝ ψ (z p)=0) ∧
      ∀ᶠ p in nhds ((0:ℝ),(1/2:ℝ)),
        relativeActionGradient hd s hs hsum (p.1 • ψ+z p) p.2-
          (inner ℝ ψ (relativeActionGradient hd s hs hsum (p.1 • ψ+z p) p.2)) • ψ=0 := by
  let N := (balancedHessianOperator d s hs).ker
  let K := Nᗮ
  obtain ⟨ψ,hψ,hψker⟩ := nonzero_hessian_kernel_unit hs hn
  let ψN : N := ⟨ψ,hψker⟩
  let line : ℝ →L[ℝ] N := (ContinuousLinearMap.id ℝ ℝ).smulRight ψN
  let C : ℝ × ℝ → N × ℝ := fun p => (line p.1,p.2)
  have hC0 : C (0,1/2)=((0:N),(1/2:ℝ)) := by simp [C]
  have hC : AnalyticAt ℝ C ((0:ℝ),(1/2:ℝ)) := by
    exact (AnalyticAt.comp (x:=((0:ℝ),(1/2:ℝ))) (f:=fun p : ℝ × ℝ => p.1)
      (line.analyticAt 0) analyticAt_fst).prod analyticAt_snd
  obtain ⟨Z,hZa,hZ0,hZe,_⟩ := balanced_projected_analytic_reduction hd hs hsum hstat
  let z : ℝ × ℝ → LatticeL2 := fun p => (Z (C p):LatticeL2)
  have hZC : AnalyticAt ℝ (fun p => Z (C p)) ((0:ℝ),(1/2:ℝ)) :=
    AnalyticAt.comp_of_eq hZa hC hC0
  have hza : AnalyticAt ℝ z (0,1/2) :=
    AnalyticAt.comp (x:=((0:ℝ),(1/2:ℝ))) (f:=fun p : ℝ × ℝ => Z (C p))
      (K.subtypeL.analyticAt _) hZC
  have hz0 : z (0,1/2)=0 := by simp only [z,hC0,hZ0,Submodule.coe_zero]
  have hperp : ∀ p, inner ℝ ψ (z p)=0 := fun p =>
    N.inner_right_of_mem_orthogonal (show ψ ∈ N from hψker) (Z (C p)).property
  have hEq : ∀ᶠ p in nhds ((0:ℝ),(1/2:ℝ)),
      K.orthogonalProjectionOnto
        (relativeActionGradient hd s hs hsum (p.1 • ψ+z p) p.2)=0 := by
    have hcont : Filter.Tendsto C (nhds ((0:ℝ),(1/2:ℝ)))
        (nhds ((0:N),(1/2:ℝ))) := by simpa only [ContinuousAt,hC0] using hC.continuousAt
    filter_upwards [hcont.eventually hZe] with p hp
    exact hp
  refine ⟨ψ,z,hψ,hψker,hza,hz0,hperp,?_⟩
  filter_upwards [hEq] with p hp
  exact hessian_projection_zero_unit hd hs hψ hψker hp

def reducedProfile (ψ : LatticeL2) (z : ℝ × ℝ → LatticeL2) (p : ℝ × ℝ) : LatticeL2 :=
  p.1 • ψ+z p

def scalarRelativeAction (d : ℝ) (s : ℤ → ℝ) (ψ : LatticeL2)
    (z : ℝ × ℝ → LatticeL2) (p : ℝ × ℝ) : ℝ :=
  relativeAction d p.2 s (reducedProfile ψ z p)

theorem reduced_profile_analytic {ψ : LatticeL2} {z : ℝ × ℝ → LatticeL2}
    {p : ℝ × ℝ} (hz : AnalyticAt ℝ z p) : AnalyticAt ℝ (reducedProfile ψ z) p := by
  let line : ℝ →L[ℝ] LatticeL2 := (ContinuousLinearMap.id ℝ ℝ).smulRight ψ
  exact (AnalyticAt.comp (x:=p) (f:=fun q : ℝ × ℝ => q.1)
    (line.analyticAt p.1) analyticAt_fst).add hz

theorem scalar_relative_action_analytic {d : ℝ} (hd : 0 < d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s))
    {ψ : LatticeL2} {z : ℝ × ℝ → LatticeL2} {p : ℝ × ℝ}
    (hz : AnalyticAt ℝ z p) : AnalyticAt ℝ (scalarRelativeAction d s ψ z) p := by
  exact AnalyticAt.comp (x:=p)
    (f:=fun q : ℝ × ℝ => (reducedProfile ψ z q,q.2))
    (relative_action_joint_analytic hd hs hsum (reducedProfile ψ z p,p.2))
    ((reduced_profile_analytic hz).prod analyticAt_snd)

theorem reduced_profile_kernel_coordinate {ψ : LatticeL2} (hψ : ‖ψ‖=1)
    {z : ℝ × ℝ → LatticeL2} (hperp : ∀ p, inner ℝ ψ (z p)=0) (p : ℝ × ℝ) :
    inner ℝ ψ (reducedProfile ψ z p)=p.1 := by
  simp [reducedProfile,inner_add_right,real_inner_smul_right,hψ,hperp]

theorem scalar_reduced_critical_stationary {d : ℝ} (hd : 0 < d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s))
    {ψ : LatticeL2} (hψ : ‖ψ‖=1) {z : ℝ × ℝ → LatticeL2}
    (hperp : ∀ p, inner ℝ ψ (z p)=0) {p : ℝ × ℝ}
    (hz : AnalyticAt ℝ z p)
    (hproj : relativeActionGradient hd s hs hsum (reducedProfile ψ z p) p.2-
      (inner ℝ ψ (relativeActionGradient hd s hs hsum (reducedProfile ψ z p) p.2)) • ψ=0)
    (hcritical : HasDerivAt (fun x => scalarRelativeAction d s ψ z (x,p.2)) 0 p.1) :
    ∀ k, lineResidual p.2 d (fun j => s j+reducedProfile ψ z p j) k=0 := by
  have hslice : AnalyticAt ℝ (fun x : ℝ => z (x,p.2)) p.1 :=
    AnalyticAt.comp (x:=p.1) (f:=fun x : ℝ => (x,p.2)) hz
      (analyticAt_id.prod analyticAt_const)
  exact reduced_relative_action_stationary hd hs hsum p.2 hψ
    hslice.differentiableAt.hasDerivAt (Filter.Eventually.of_forall (fun x => hperp (x,p.2)))
    hproj hcritical

/-- Stationary isolation rules out a locally constant reduced action. -/
theorem scalar_relative_action_nonconstant_of_isolation {d : ℝ} (hd : 0 < d)
    {s : ℤ → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hsum : Summable (balancedActionTerm d s))
    {ψ : LatticeL2} (hψ : ‖ψ‖=1) {z : ℝ × ℝ → LatticeL2}
    (hza : AnalyticAt ℝ z (0,1/2)) (hz0 : z (0,1/2)=0)
    (hperp : ∀ p, inner ℝ ψ (z p)=0)
    (hproj : ∀ᶠ p in nhds ((0:ℝ),(1/2:ℝ)),
      relativeActionGradient hd s hs hsum (reducedProfile ψ z p) p.2-
        (inner ℝ ψ (relativeActionGradient hd s hs hsum (reducedProfile ψ z p) p.2)) • ψ=0)
    (hiso : ∃ ε : ℝ, 0 < ε ∧ ∀ v : LatticeL2, ‖v‖ < ε →
      (∀ k, lineResidual (1/2) d (fun j => s j+v j) k=0) → v=0) :
    ¬ ∀ᶠ t in nhds (0:ℝ),
      scalarRelativeAction d s ψ z (t,1/2)=scalarRelativeAction d s ψ z (0,1/2) := by
  intro hconst
  obtain ⟨ε,hε,hiso⟩ := hiso
  have hV0 : reducedProfile ψ z (0,1/2)=0 := by
    simp only [reducedProfile,zero_smul,hz0,zero_add]
  have hslice : Filter.Tendsto (fun t : ℝ => (t,(1/2:ℝ))) (nhds 0)
      (nhds ((0:ℝ),(1/2:ℝ))) := continuousAt_id.prodMk continuousAt_const
  have hsmall : ∀ᶠ p in nhds ((0:ℝ),(1/2:ℝ)), ‖reducedProfile ψ z p‖ < ε :=
    (reduced_profile_analytic hza).continuousAt.norm
      (Iio_mem_nhds (by simpa only [hV0,norm_zero] using hε))
  have heq : ∀ᶠ t in nhds (0:ℝ), t=0 := by
    filter_upwards [hconst.eventually_nhds,hslice.eventually hza.eventually_analyticAt,
      hslice.eventually hproj,hslice.eventually hsmall] with t ht hzt hpt hst
    have hcritical : HasDerivAt (fun x => scalarRelativeAction d s ψ z (x,1/2)) 0 t :=
      (hasDerivAt_const t (scalarRelativeAction d s ψ z (0,1/2))).congr_of_eventuallyEq ht
    have hstat := scalar_reduced_critical_stationary hd hs hsum hψ hperp hzt hpt hcritical
    have hv := hiso (reducedProfile ψ z (t,1/2)) hst hstat
    have hc := reduced_profile_kernel_coordinate hψ hperp (t,1/2)
    rw [hv,inner_zero_right] at hc
    exact hc.symm
  obtain ⟨r,hr,hbound⟩ := Metric.eventually_nhds_iff.mp heq
  have hh : r/2=0 := hbound (by
    rw [Real.dist_eq,sub_zero,abs_of_pos (half_pos hr)]
    linarith)
  linarith

end Pinning.Lattice
