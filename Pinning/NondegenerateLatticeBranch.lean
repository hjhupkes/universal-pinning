import Pinning.NearbyStationaryFront
import Pinning.RelativeGradient
import Mathlib.Analysis.Calculus.ImplicitContDiff

set_option autoImplicit false
noncomputable section
namespace Pinning.Lattice

open scoped Topology ContDiff

/-- Analytic implicit continuation with a supplied derivative equivalence.
    Both the equation and uniqueness are conclusions, not premises. -/
theorem analytic_implicit_branch {P H : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {F : P × H → H} {p0 : P}
    (ha : AnalyticAt ℝ F (p0,0)) (e : H ≃L[ℝ] H)
    (hd : HasFDerivAt (fun v : H => F (p0,v)) (e : H →L[ℝ] H) 0) :
    ∃ v : P → H, AnalyticAt ℝ v p0 ∧ v p0=0 ∧
      (∀ᶠ p in nhds p0, F (p,v p)=F (p0,0)) ∧
      (∀ᶠ q in nhds (p0,(0:H)), F q=F (p0,0) ↔ v q.1=q.2) := by
  have hfull := ha.differentiableAt.hasFDerivAt
  have hslice := hfull.comp (0:H) (hasFDerivAt_prodMk_right p0 (0:H))
  have hpartial : fderiv ℝ F (p0,0) ∘L ContinuousLinearMap.inr ℝ P H=
      (e : H →L[ℝ] H) := by
    convert hslice.unique hd using 1
  have hi : (fderiv ℝ F (p0,0) ∘L ContinuousLinearMap.inr ℝ P H).IsInvertible := by
    rw [hpartial]
    exact ContinuousLinearMap.isInvertible_equiv
  have hc : ContDiffAt ℝ ω F (p0,(0:H)) := ha.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  exact ⟨hc.implicitFunction hn hi,(hc.contDiffAt_implicitFunction hn hi).analyticAt,
    hc.implicitFunction_apply_self hn hi,hc.eventually_apply_implicitFunction hn hi,
    hc.eventually_apply_eq_iff_implicitFunction hn hi⟩

/-- The actual balanced gradient vanishes at the origin when the
    supplied background solves every balanced stationary equation. -/
theorem relative_gradient_zero_of_stationary (d : ℝ) (B : RelativeActionBackground)
    (hstat : ∀ k, lineResidual (1/2) d B.profile k=0) :
    relativeGradient d B 0 (1/2)=0 := by
  apply Subtype.ext
  funext k
  change relativeGradient d B 0 (1/2) k=0
  rw [relative_gradient_apply]
  have he : (fun j => B.profile j+(0:LatticeL2) j)=B.profile := by
    funext j
    change B.profile j+0=B.profile j
    exact add_zero _
  rw [he,hstat,neg_zero]

end Pinning.Lattice

namespace Pinning

open Pinning.Lattice

/-- All solutions in a neighborhood of the nondegenerate balanced profile lie on the branch. -/
theorem analytic_unique_branch {d : ℝ} (hd : 0 < d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s))
    (hstat : ∀ k, lineResidual (1/2) d s k=0)
    (hker : (balancedHessianOperator d s hs).ker=⊥) :
    ∃ v : ℝ → LatticeL2, AnalyticAt ℝ v (1/2) ∧ v (1/2)=0 ∧
      (∀ᶠ b in nhds (1/2:ℝ), relativeActionGradient hd s hs hsum (v b) b=0) ∧
      (∀ᶠ q : ℝ × LatticeL2 in nhds (1/2,0), relativeActionGradient hd s hs hsum q.2 q.1=0 ↔ v q.1=q.2) := by
  let B := relativeActionBackground hd s hs hsum
  let A := balancedHessianOperator d s hs
  have hArange : A.range=⊤ := by
    rw [balanced_hessian_range_eq_orthogonal_kernel hd.le hs hsum,hker]
    simp
  let e : LatticeL2 ≃L[ℝ] LatticeL2 :=
    ContinuousLinearEquiv.ofBijective A hker hArange
  let F : ℝ × LatticeL2 → LatticeL2 := fun p => relativeGradient d B p.2 p.1
  have ha : AnalyticAt ℝ F (1/2,0) := by
    have hp : AnalyticAt ℝ (fun p : ℝ × LatticeL2 => (p.2,p.1))
        ((1/2:ℝ),(0:LatticeL2)) := analyticAt_snd.prod analyticAt_fst
    exact AnalyticAt.comp (x:=((1/2:ℝ),(0:LatticeL2)))
      (f:=fun p : ℝ × LatticeL2 => (p.2,p.1))
      (relative_gradient_joint_analytic d B (0,1/2)) hp
  have hder : HasFDerivAt (fun v : LatticeL2 => F (1/2,v))
      (e : LatticeL2 →L[ℝ] LatticeL2) 0 :=
    relative_gradient_hasFDerivAt_balance d B
  obtain ⟨v,hva,hv0,heq,hunique⟩ := analytic_implicit_branch ha e hder
  have hzero : F (1/2,0)=0 := relative_gradient_zero_of_stationary d B hstat
  rw [hzero] at heq hunique
  exact ⟨v,hva,hv0,heq,hunique⟩

end Pinning

namespace Pinning.Lattice

/-- Nondegenerate continuation for the cubic lattice, including
    analyticity, stationarity, range, strict spatial order and both ends. -/
theorem nondegenerate_balanced_lattice_branch {d : ℝ} (hd : 0 < d)
    {s : ℤ → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hsum : Summable (balancedActionTerm d s))
    (hstep : ∀ k, s (k+1) < s k)
    (hl : Filter.Tendsto s Filter.atBot (nhds 1))
    (hr : Filter.Tendsto s Filter.atTop (nhds 0))
    (hstat : ∀ k, lineResidual (1/2) d s k=0)
    (hker : (balancedHessianOperator d s hs).ker=⊥) :
    ∃ v : ℝ → LatticeL2, AnalyticAt ℝ v (1/2) ∧ v (1/2)=0 ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ ∀ b : ℝ, |b-1/2| < δ →
        (∀ k, lineResidual b d (fun j => s j+v b j) k=0) ∧
        (∀ k, 0 < s k+v b k ∧ s k+v b k < 1) ∧
        StrictAnti (fun k => s k+v b k) ∧
        Filter.Tendsto (fun k => s k+v b k) Filter.atBot (nhds 1) ∧
        Filter.Tendsto (fun k => s k+v b k) Filter.atTop (nhds 0) := by
  obtain ⟨v,hva,hv0,heq,_⟩ := Pinning.analytic_unique_branch hd hs hsum hstat hker
  obtain ⟨ρ,hρ,_,hnear⟩ := nearby_stationary_l2_front hd hstep hl hr
  have hsmall : ∀ᶠ b in nhds (1/2:ℝ), ‖v b‖ < ρ :=
    hva.continuousAt.norm (Iio_mem_nhds (by simpa only [hv0,norm_zero] using hρ))
  have he : ∀ᶠ b in nhds (1/2:ℝ),
      (∀ k, lineResidual b d (fun j => s j+v b j) k=0) ∧ ‖v b‖ < ρ := by
    filter_upwards [heq,hsmall] with b hb hnorm
    refine ⟨fun k => ?_,hnorm⟩
    have hh := congrArg (fun x : LatticeL2 => x k) hb
    change relativeGradient d (relativeActionBackground hd s hs hsum) (v b) b k=0 at hh
    rw [relative_gradient_apply] at hh
    exact neg_eq_zero.mp hh
  obtain ⟨η,hη,hηbound⟩ := Metric.eventually_nhds_iff.mp he
  let δ := min η (1/8)/2
  have hδ : 0 < δ := half_pos (lt_min hη (by norm_num))
  have hδη : δ < η := by dsimp [δ]; linarith [min_le_left η (1/8:ℝ)]
  have hδ8 : δ < 1/8 := by dsimp [δ]; linarith [min_le_right η (1/8:ℝ)]
  refine ⟨v,hva,hv0,δ,hδ,hδ8,fun b hb => ?_⟩
  have hh := hηbound (show dist b (1/2:ℝ) < η by
    simpa only [Real.dist_eq] using hb.trans hδη)
  exact ⟨hh.1,hnear b (v b) (hb.trans (hδ8.trans (by norm_num))) hh.2 hh.1⟩

end Pinning.Lattice
