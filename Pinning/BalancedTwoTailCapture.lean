import Pinning.BalancedRightTailCapture

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def reflectedLatticePerturbation (v : LatticeL2) : LatticeL2 := by
  refine ⟨fun k => -v (-k),?_⟩
  apply memℓp_gen
  have h := (real_l2_squares_summable (lp.memℓp v)).comp_injective
    (fun i j (hh : -i= -j) => by omega)
  simpa [Function.comp_def,Real.norm_eq_abs,Real.rpow_two,ENNReal.toReal_ofNat] using h

theorem reflected_lattice_norm (v : LatticeL2) : ‖reflectedLatticePerturbation v‖=‖v‖ := by
  have h : ‖reflectedLatticePerturbation v‖^2=‖v‖^2 := by
    rw [lattice_l2_norm_sq,lattice_l2_norm_sq]
    simpa only [reflectedLatticePerturbation,neg_sq,Equiv.neg_apply] using
      (Equiv.neg ℤ).tsum_eq (fun k => (v k)^2)
  nlinarith [norm_nonneg (reflectedLatticePerturbation v),norm_nonneg v]

theorem reflected_dirichlet_graph_analytic {W : ℝ → positiveLattice} {a : ℝ}
    (ha : AnalyticAt ℝ W a) :
    AnalyticAt ℝ (fun α => (1-α,1-dirichletProfile α (W α) 1)) a := by
  have hg := dirichlet_graph_analytic ha
  have hm : AnalyticAt ℝ (fun p : ℝ × ℝ => (1-p.1,1-p.2))
      (a,dirichletProfile a (W a) 1) :=
    (analyticAt_const.sub analyticAt_fst).prod (analyticAt_const.sub analyticAt_snd)
  exact AnalyticAt.comp (x:=a) (f:=fun α => (α,dirichletProfile α (W α) 1)) hm hg

theorem balanced_reflected_stationary {d : ℝ} {s : ℤ → ℝ} (v : LatticeL2)
    (hstat : ∀ k, lineResidual (1/2) d (fun j => s j+v j) k=0) :
    ∀ k, lineResidual (1/2) d
      (fun j => (1-s (-j))+reflectedLatticePerturbation v j) k=0 := by
  have he : (fun j => (1-s (-j))+reflectedLatticePerturbation v j)=
      (fun j => 1-(s (-j)+v (-j))) := by
    funext j
    change (1-s (-j))+-v (-j)=1-(s (-j)+v (-j))
    ring
  intro k
  rw [he]
  have hh := line_space_state_reflection (1/2) d (fun j => s j+v j) k
  norm_num only [show (1:ℝ)-1/2=1/2 by norm_num] at hh
  rw [hh,hstat,neg_zero]

/-- Both fixed real analytic tail branches are constructed for the actual
    front, together with one norm radius capturing every nearby stationary
    perturbation on both ends. No supplied stable/unstable curve is used. -/
theorem balanced_two_tail_capture {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hsum : Summable (balancedActionTerm d s))
    (hl : Filter.Tendsto s Filter.atBot (nhds 1))
    (hr : Filter.Tendsto s Filter.atTop (nhds 0))
    (hstat : ∀ k, lineResidual (1/2) d s k=0) :
    ∃ (L R : ℤ) (ε : ℝ) (WR WL : ℝ → positiveLattice), 0 < ε ∧
      AnalyticAt ℝ WR (s R) ∧ AnalyticAt ℝ WL (1-s L) ∧
      AnalyticAt ℝ (fun α => (α,dirichletProfile α (WR α) 1)) (s R) ∧
      AnalyticAt ℝ (fun α => (1-α,1-dirichletProfile α (WL α) 1)) (1-s L) ∧
      (∀ᶠ α in nhds (s R), ∀ k : ℤ, 0 < k →
        lineResidual (1/2) d (dirichletProfile α (WR α)) k=0) ∧
      (∀ᶠ α in nhds (1-s L), ∀ k : ℤ, 0 < k →
        lineResidual (1/2) d (fun j => 1-dirichletProfile α (WL α) j) k=0) ∧
      (∀ α : ℝ, dirichletProfile α (WR α) 0=α ∧
        Filter.Tendsto (dirichletProfile α (WR α)) Filter.atTop (nhds 0) ∧
        1-dirichletProfile α (WL α) 0=1-α ∧
        Filter.Tendsto (fun k => 1-dirichletProfile α (WL α) k) Filter.atTop (nhds 1)) ∧
      (∀ k : ℤ, 0 ≤ k → dirichletProfile (s R) (WR (s R)) k=s (k+R)) ∧
      (∀ k : ℤ, 0 ≤ k → 1-dirichletProfile (1-s L) (WL (1-s L)) k=s (L-k)) ∧
      ∀ v : LatticeL2, ‖v‖ < ε →
        (∀ k, lineResidual (1/2) d (fun j => s j+v j) k=0) →
        (∀ k : ℤ, 0 ≤ k → dirichletProfile (s R+v R) (WR (s R+v R)) k=
          s (k+R)+v (k+R)) ∧
        (∀ k : ℤ, 0 ≤ k →
          1-dirichletProfile (1-s L-v L) (WL (1-s L-v L)) k=s (L-k)+v (L-k)) := by
  have hwell := balanced_finite_action_well_summable hd hsum
  obtain ⟨R,εR,WR,hεR,hWR,hΓR,hER,hendR,hcapR⟩ :=
    balanced_right_tail_capture hd hs hwell hr
  let t : ℤ → ℝ := fun k => 1-s (-k)
  have ht : ∀ k, 0 ≤ t k ∧ t k ≤ 1 := by
    intro k
    dsimp only [t]
    constructor <;> linarith [(hs (-k)).1,(hs (-k)).2]
  have hwellt : Summable (fun k => balancedWell (t k)) := by
    have hh := hwell.comp_injective (fun i j (h : -i= -j) => by omega)
    convert hh using 1
    funext k
    dsimp [balancedWell,t]
    ring
  have htr : Filter.Tendsto t Filter.atTop (nhds 0) := by
    have hh := (tendsto_const_nhds : Filter.Tendsto (fun _ : ℤ => (1:ℝ))
      Filter.atTop (nhds 1)).sub (hl.comp Filter.tendsto_neg_atTop_atBot)
    simpa only [t,Function.comp_def,Pi.sub_apply,sub_self] using hh
  obtain ⟨Q,εL,WL,hεL,hWL,_hΓL,hEL,hendL,hcapL⟩ :=
    balanced_right_tail_capture hd ht hwellt htr
  let L := -Q
  have hELhigh : ∀ᶠ α in nhds (1-s L), ∀ k : ℤ, 0 < k →
      lineResidual (1/2) d (fun j => 1-dirichletProfile α (WL α) j) k=0 := by
    filter_upwards [hEL] with α hα k hk
    have hh := line_state_reflection (1/2) d (dirichletProfile α (WL α)) k
    norm_num only [show (1:ℝ)-1/2=1/2 by norm_num] at hh
    rw [hh,hα k hk,neg_zero]
  have hends : ∀ α : ℝ, dirichletProfile α (WR α) 0=α ∧
      Filter.Tendsto (dirichletProfile α (WR α)) Filter.atTop (nhds 0) ∧
      1-dirichletProfile α (WL α) 0=1-α ∧
      Filter.Tendsto (fun k => 1-dirichletProfile α (WL α) k) Filter.atTop (nhds 1) := by
    intro α
    have hh := (tendsto_const_nhds : Filter.Tendsto (fun _ : ℤ => (1:ℝ))
      Filter.atTop (nhds 1)).sub (hendL α).2
    exact ⟨(hendR α).1,(hendR α).2,by rw [(hendL α).1],by simpa only [sub_zero] using hh⟩
  have hcap : ∀ v : LatticeL2, ‖v‖ < min εR εL →
      (∀ k, lineResidual (1/2) d (fun j => s j+v j) k=0) →
      (∀ k : ℤ, 0 ≤ k → dirichletProfile (s R+v R) (WR (s R+v R)) k=
        s (k+R)+v (k+R)) ∧
      (∀ k : ℤ, 0 ≤ k →
        1-dirichletProfile (1-s L-v L) (WL (1-s L-v L)) k=s (L-k)+v (L-k)) := by
    intro v hv hvstat
    refine ⟨hcapR v (hv.trans_le (min_le_left _ _)) hvstat,fun k hk => ?_⟩
    have hrv : ‖reflectedLatticePerturbation v‖ < εL := by
      rw [reflected_lattice_norm]
      exact hv.trans_le (min_le_right _ _)
    have hh := hcapL (reflectedLatticePerturbation v) hrv
      (balanced_reflected_stationary v hvstat) k hk
    change dirichletProfile ((1-s (-Q))+-v (-Q))
      (WL ((1-s (-Q))+-v (-Q))) k=
      (1-s (-(k+Q)))+-v (-(k+Q)) at hh
    have he : -(k+Q)=L-k := by dsimp [L]; omega
    rw [he] at hh
    change 1-dirichletProfile ((1-s (-Q))-v (-Q))
      (WL ((1-s (-Q))-v (-Q))) k=s (L-k)+v (L-k)
    rw [show (1-s (-Q))-v (-Q)=(1-s (-Q))+-v (-Q) by ring,hh]
    ring
  have hz : ∀ k : ℤ, (0:LatticeL2) k=0 := fun _ => rfl
  have hzero : ∀ k, lineResidual (1/2) d (fun j => s j+(0:LatticeL2) j) k=0 := by
    simpa only [hz,add_zero] using hstat
  have hb := hcap 0 (by simpa only [norm_zero] using lt_min hεR hεL) hzero
  refine ⟨L,R,min εR εL,WR,WL,lt_min hεR hεL,hWR,hWL,hΓR,
    reflected_dirichlet_graph_analytic hWL,hER,hELhigh,hends,?_,?_,hcap⟩
  · simpa only [hz,add_zero] using hb.1
  · simpa only [hz,sub_zero,add_zero] using hb.2

end
end Pinning.Lattice
