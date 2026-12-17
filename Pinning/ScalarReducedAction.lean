import Pinning.ScalarKernelReduction
import Pinning.RelativeActionMinimum
import Pinning.ScalarMinimumPersistence

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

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

/-- Stationary isolation forces nonconstancy of the actual reduced action.
    Isolation is the only unproved geometric input in this theorem. -/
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

end
end Pinning.Lattice
