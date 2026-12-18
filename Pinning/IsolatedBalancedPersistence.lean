import Pinning.LyapunovSchmidtReduction
import Pinning.ScalarMinimumPersistence

set_option autoImplicit false
noncomputable section
namespace Pinning.Lattice

/-- Full lattice pinning near an isolated balanced minimizer.
    All analytic reduction and scalar persistence inputs are constructed;
    only the displayed stationary-isolation hypothesis remains geometric. -/
theorem isolated_balanced_lattice_pinning {d : ℝ} (hd : 0 < d)
    {s : ℤ → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hsum : Summable (balancedActionTerm d s))
    (hstep : ∀ k, s (k+1) < s k)
    (hl : Filter.Tendsto s Filter.atBot (nhds 1))
    (hr : Filter.Tendsto s Filter.atTop (nhds 0))
    (hstat : ∀ k, lineResidual (1/2) d s k=0)
    (hmin : ∀ v : LatticeL2, (∑' k, balancedActionTerm d s k) ≤
      ∑' k, balancedActionTerm d (fun j => s j+v j) k)
    (hiso : ∃ ε : ℝ, 0 < ε ∧ ∀ v : LatticeL2, ‖v‖ < ε →
      (∀ k, lineResidual (1/2) d (fun j => s j+v j) k=0) → v=0) :
    ∃ η : ℝ, 0 < η ∧ η < 1/8 ∧ ∀ b : ℝ, |b-1/2| < η →
      ∃ v : LatticeL2,
        (∀ k, lineResidual b d (fun j => s j+v j) k=0) ∧
        (∀ k, 0 < s k+v k ∧ s k+v k < 1) ∧ StrictAnti (fun k => s k+v k) ∧
        Filter.Tendsto (fun k => s k+v k) Filter.atBot (nhds 1) ∧
        Filter.Tendsto (fun k => s k+v k) Filter.atTop (nhds 0) := by
  by_cases hn : (balancedHessianOperator d s hs).ker=⊥
  · obtain ⟨v,_hva,_hv0,δ,hδ,hδsmall,hv⟩ :=
      nondegenerate_balanced_lattice_branch hd hs hsum hstep hl hr hstat hn
    exact ⟨δ,hδ,hδsmall,fun b hb => ⟨v b,hv b hb⟩⟩
  obtain ⟨ψ,z,hψ,_hψker,hza,hz0,hperp,hproj⟩ :=
    balanced_scalar_analytic_reduction hd hs hsum hstat hn
  let g := scalarRelativeAction d s ψ z
  have hga : AnalyticAt ℝ g (0,1/2) := scalar_relative_action_analytic hd hs hsum hza
  have hφ := balanced_relative_action_minimum hd.le hs hsum hmin
  have hg0 : g (0,1/2)=0 := by
    change relativeAction d (1/2) s (0 • ψ+z (0,1/2))=0
    rw [zero_smul,hz0,zero_add]
    exact hφ.1
  have hgm : IsLocalMin (fun t : ℝ => g (t,1/2)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change g (0,1/2) ≤ g (t,1/2)
    rw [hg0]
    exact hφ.2 _
  have hgn : ¬ ∀ᶠ t in nhds (0:ℝ), g (t,1/2)=g (0,1/2) :=
    scalar_relative_action_nonconstant_of_isolation hd hs hsum hψ hza hz0 hperp hproj hiso
  obtain ⟨ρ,hρ,_hρsmall,hnear⟩ := nearby_stationary_l2_front hd hstep hl hr
  have hV0 : reducedProfile ψ z (0,1/2)=0 := by
    simp only [reducedProfile,zero_smul,hz0,zero_add]
  have hsmall : ∀ᶠ p in nhds ((0:ℝ),(1/2:ℝ)), ‖reducedProfile ψ z p‖ < ρ :=
    (reduced_profile_analytic hza).continuousAt.norm
      (Iio_mem_nhds (by simpa only [hV0,norm_zero] using hρ))
  have hgood : ∀ᶠ p in nhds ((0:ℝ),(1/2:ℝ)),
      AnalyticAt ℝ z p ∧
      (relativeActionGradient hd s hs hsum (reducedProfile ψ z p) p.2-
        (inner ℝ ψ (relativeActionGradient hd s hs hsum (reducedProfile ψ z p) p.2)) • ψ=0) ∧
      ‖reducedProfile ψ z p‖ < ρ := by
    filter_upwards [hza.eventually_analyticAt,hproj,hsmall] with p hp hq hn
    exact ⟨hp,hq,hn⟩
  obtain ⟨ε,hε,hεbound⟩ := Metric.eventually_nhds_iff.mp hgood
  obtain ⟨r,δ,hr0,hrε,hδ,hcritical⟩ :=
    analytic_scalar_minimum_persistence hga hgm hgn (half_pos hε)
  let η := min δ (min (ε/2) (1/8))/2
  have hη : 0 < η := half_pos (lt_min hδ (lt_min (half_pos hε) (by norm_num)))
  have hηδ : η < δ := by dsimp [η]; linarith [min_le_left δ (min (ε/2) (1/8:ℝ))]
  have hηε : η < ε/2 := by
    have hh := (min_le_right δ (min (ε/2) (1/8:ℝ))).trans (min_le_left (ε/2) (1/8:ℝ))
    dsimp [η]; linarith
  have hη8 : η < 1/8 := by
    have hh := (min_le_right δ (min (ε/2) (1/8:ℝ))).trans (min_le_right (ε/2) (1/8:ℝ))
    dsimp [η]; linarith
  refine ⟨η,hη,hη8,fun b hb => ?_⟩
  obtain ⟨t,ht,hct,_hvalue⟩ := hcritical b (hb.trans hηδ)
  have htε : |t| < ε := (abs_lt.mpr ht).trans (hrε.trans (half_lt_self hε))
  have hbε : |b-1/2| < ε := hb.trans (hηε.trans (half_lt_self hε))
  have hh := hεbound (show dist (t,b) ((0:ℝ),(1/2:ℝ)) < ε by
    simpa only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] using And.intro htε hbε)
  have heq := scalar_reduced_critical_stationary hd hs hsum hψ hperp hh.1 hh.2.1 hct
  exact ⟨reducedProfile ψ z (t,b),heq,
    hnear b (reducedProfile ψ z (t,b)) (hb.trans (hη8.trans (by norm_num))) hh.2.2 heq⟩

end Pinning.Lattice
