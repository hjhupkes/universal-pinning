import Pinning.NondegenerateLatticeBranch

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- Analytic Lyapunov--Schmidt solution of the actual projected cubic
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

end
end Pinning.Lattice
