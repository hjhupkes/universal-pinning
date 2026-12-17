import Pinning.FiniteEnergyRightTail

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem dirichlet_profile_positive (α : ℝ) (w : positiveLattice) {k : ℤ} (hk : 0 < k) :
    dirichletProfile α w k=(w:LatticeL2) k := by
  change (Pi.single (0:ℤ) α : ℤ → ℝ) k+(w:LatticeL2) k= _
  have hsingle : (Pi.single (0:ℤ) α : ℤ → ℝ) k=0 := by simp [show k ≠ 0 by omega]
  rw [hsingle,zero_add]

theorem dirichlet_graph_analytic {W : ℝ → positiveLattice} {a : ℝ}
    (ha : AnalyticAt ℝ W a) :
    AnalyticAt ℝ (fun α => (α,dirichletProfile α (W α) 1)) a := by
  have hw : AnalyticAt ℝ (fun α => (W α:LatticeL2)) a :=
    AnalyticAt.comp (x:=a) (f:=W) (positiveLattice.subtypeL.analyticAt _) ha
  have he : AnalyticAt ℝ (fun α => (W α:LatticeL2) 1) a :=
    AnalyticAt.comp (x:=a) (f:=fun α => (W α:LatticeL2))
      ((lp.evalCLM ℝ (fun _ : ℤ => ℝ) 2 1).analyticAt _) hw
  have hg := analyticAt_id.prod he
  simpa only [dirichlet_profile_positive (k:=1) _ _ (by norm_num),id_eq] using hg

theorem perturbed_tail_alignment {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hwell : Summable (fun k => balancedWell (s k))) {N0 : ℤ}
    (hhalf : ∀ k, N0 < k → s k ≤ 1/2) (n : ℕ) (v : LatticeL2)
    (k : ℤ) (hk : 0 ≤ k) :
    dirichletProfile (s (N0+(n:ℤ))+v (N0+(n:ℤ)))
      (positiveEnergyTail hs hwell hhalf n+
        positiveRestriction (latticeShift (N0+(n:ℤ)) v)) k=
      s (k+(N0+(n:ℤ)))+v (k+(N0+(n:ℤ))) := by
  by_cases hk0 : k=0
  · subst k
    rw [dirichlet_profile_boundary,zero_add]
  · have hkpos : 0 < k := by omega
    rw [dirichlet_profile_positive _ _ hkpos]
    change (positiveEnergyTail hs hwell hhalf n:LatticeL2) k+
      (positiveRestriction (latticeShift (N0+(n:ℤ)) v):LatticeL2) k= _
    rw [positive_energy_tail_apply,ite_eq_left hkpos,positive_restriction_apply,ite_eq_left hkpos,
      lattice_shift_apply]

theorem perturbed_tail_stationary {d : ℝ} {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hwell : Summable (fun k => balancedWell (s k))) {N0 : ℤ}
    (hhalf : ∀ k, N0 < k → s k ≤ 1/2) (n : ℕ) (v : LatticeL2)
    (hstat : ∀ k, lineResidual (1/2) d (fun j => s j+v j) k=0) :
    ∀ k : ℤ, 0 < k → lineResidual (1/2) d
      (dirichletProfile (s (N0+(n:ℤ))+v (N0+(n:ℤ)))
        (positiveEnergyTail hs hwell hhalf n+
          positiveRestriction (latticeShift (N0+(n:ℤ)) v))) k=0 := by
  intro k hk
  dsimp only [lineResidual,ray]
  rw [perturbed_tail_alignment hs hwell hhalf n v (k-1) (by omega),
    perturbed_tail_alignment hs hwell hhalf n v k hk.le,
    perturbed_tail_alignment hs hwell hhalf n v (k+1) (by omega)]
  simpa only [lineResidual,ray,
    show k-1+(N0+(n:ℤ))=k+(N0+(n:ℤ))-1 by omega,
    show k+1+(N0+(n:ℤ))=k+(N0+(n:ℤ))+1 by omega] using hstat (k+(N0+(n:ℤ)))

/-- Actual analytic right-tail capture for any finite-energy stationary
    front. The curve, cutoff and uniform perturbation radius are constructed. -/
theorem balanced_right_tail_capture {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hwell : Summable (fun k => balancedWell (s k)))
    (hr : Filter.Tendsto s Filter.atTop (nhds 0)) :
    ∃ (N : ℤ) (ε : ℝ) (W : ℝ → positiveLattice), 0 < ε ∧
      AnalyticAt ℝ W (s N) ∧
      AnalyticAt ℝ (fun α => (α,dirichletProfile α (W α) 1)) (s N) ∧
      (∀ᶠ α in nhds (s N), ∀ k : ℤ, 0 < k →
        lineResidual (1/2) d (dirichletProfile α (W α)) k=0) ∧
      (∀ α : ℝ, dirichletProfile α (W α) 0=α ∧
        Filter.Tendsto (dirichletProfile α (W α)) Filter.atTop (nhds 0)) ∧
      ∀ v : LatticeL2, ‖v‖ < ε →
        (∀ k, lineResidual (1/2) d (fun j => s j+v j) k=0) →
        ∀ k : ℤ, 0 ≤ k → dirichletProfile (s N+v N) (W (s N+v N)) k=
          s (k+N)+v (k+N) := by
  obtain ⟨W,hWa,_hW0,hWe,hWu,hWends⟩ := analytic_balanced_dirichlet_tail hd
  obtain ⟨r,hr0,hrbound⟩ := Metric.eventually_nhds_iff.mp hWu
  obtain ⟨N0,hhalf⟩ := Filter.eventually_atTop.mp
    (hr.eventually (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)))
  have hhalf' : ∀ k : ℤ, N0 < k → s k ≤ 1/2 := fun k hk => (hhalf k hk.le).le
  let N : ℕ → ℤ := fun n => N0+(n:ℤ)
  let U : ℕ → positiveLattice := positiveEnergyTail hs hwell hhalf'
  have hN : Filter.Tendsto N Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.mpr
    intro a
    exact Filter.eventually_atTop.mpr ⟨(a-N0).toNat,fun n hn => by dsimp [N]; omega⟩
  have hα : Filter.Tendsto (fun n => s (N n)) Filter.atTop (nhds 0) := hr.comp hN
  have hU : Filter.Tendsto (fun n => ‖U n‖) Filter.atTop (nhds 0) :=
    positive_energy_tail_norm_zero hs hwell hhalf'
  have hgood : ∀ᶠ n in Filter.atTop, |s (N n)| < r/4 ∧ ‖U n‖ < r/4 ∧
      AnalyticAt ℝ W (s (N n)) ∧
      ∀ᶠ α in nhds (s (N n)), ∀ k : ℤ, 0 < k →
        lineResidual (1/2) d (dirichletProfile α (W α)) k=0 := by
    filter_upwards [hα.abs.eventually (eventually_lt_nhds
        (show |(0:ℝ)| < r/4 by rw [abs_zero]; positivity)),
      hU.eventually (eventually_lt_nhds (show (0:ℝ) < r/4 by positivity)),
      hα.eventually hWa.eventually_analyticAt,hα.eventually hWe.eventually_nhds]
      with n ha hu han he
    exact ⟨ha,hu,han,he⟩
  obtain ⟨n,hn⟩ := hgood.exists
  refine ⟨N n,r/4,W,by positivity,hn.2.2.1,
    dirichlet_graph_analytic hn.2.2.1,hn.2.2.2,hWends,fun v hv hstat k hk => ?_⟩
  let w := U n+positiveRestriction (latticeShift (N n) v)
  have hαbound : |s (N n)+v (N n)| < r := by
    have hvk : |v (N n)| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using
        (lp.norm_apply_le_norm (by norm_num : (2:ENNReal)≠0) v (N n))
    have ht := abs_add_le (s (N n)) (v (N n))
    linarith [hn.1]
  have hwbound : ‖w‖ < r := by
    have hnorm : ‖positiveRestriction (latticeShift (N n) v)‖ ≤ ‖v‖ :=
      (positive_restriction_norm _).trans (le_of_eq (lattice_shift_norm _ _))
    have ht := norm_add_le (U n) (positiveRestriction (latticeShift (N n) v))
    dsimp only [w]
    linarith [hn.2.1]
  have hp := hrbound (show dist (s (N n)+v (N n),w)
      ((0:ℝ),(0:positiveLattice)) < r by
    simpa only [Prod.dist_eq,Real.dist_eq,sub_zero,dist_zero_right,Real.norm_eq_abs,max_lt_iff] using
      And.intro hαbound hwbound)
  have htail := perturbed_tail_stationary hs hwell hhalf' n v hstat
  have hmatch : W (s (N n)+v (N n))=w := hp.mp htail
  rw [hmatch]
  exact perturbed_tail_alignment hs hwell hhalf' n v k hk

end
end Pinning.Lattice
