import Pinning.BalancedTailIdentification
import Pinning.StationaryCurveIsolation

set_option autoImplicit false
noncomputable section
namespace Pinning

open Filter
open scoped Topology
open Pinning.Lattice

theorem stationary_left_halfline {d : ℝ} {u : ℤ → ℝ}
    (hstat : ∀ k, lineResidual (1/2) d u k=0) (L : ℤ) :
    ∀ n : ℕ, 0 < n →
      halfLineResidual (f (1/2)) d (fun m => u (L-(m:ℤ))) n=0 := by
  intro n hn
  have hs : L-((n+1:ℕ):ℤ)=(L-(n:ℤ))-1 := by omega
  have hp : L-((n-1:ℕ):ℤ)=(L-(n:ℤ))+1 := by omega
  have he := hstat (L-(n:ℤ))
  dsimp only [lineResidual,stationaryResidual] at he
  simp only [halfLineResidual,hs,hp]
  linear_combination he

theorem stationary_right_complement_halfline {d : ℝ} {u : ℤ → ℝ}
    (hstat : ∀ k, lineResidual (1/2) d u k=0) (R : ℤ) :
    ∀ n : ℕ, 0 < n →
      halfLineResidual (f (1/2)) d (fun m => 1-u (R+(m:ℤ))) n=0 := by
  intro n hn
  have hs : R+((n+1:ℕ):ℤ)=(R+(n:ℤ))+1 := by omega
  have hp : R+((n-1:ℕ):ℤ)=(R+(n:ℤ))-1 := by omega
  have he := hstat (R+(n:ℤ))
  dsimp only [lineResidual,stationaryResidual] at he
  simp only [halfLineResidual,hs,hp]
  have hc : f (1/2) (1-u (R+(n:ℤ))) = -f (1/2) (u (R+(n:ℤ))) := by
    unfold f; ring
  rw [hc]
  linear_combination -he

theorem integer_two_tail_cutoffs {w : ℤ → ℝ}
    (hl : Tendsto w atBot (nhds 0)) (hr : Tendsto w atTop (nhds 1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L R : ℤ, L ≤ 0 ∧ 0 ≤ R ∧
      (∀ n : ℕ, |w (L-(n:ℤ))| < δ) ∧
      (∀ n : ℕ, |1-w (R+(n:ℤ))| < δ) := by
  have hleft : ∀ᶠ k in atBot, |w k| < δ := by
    exact hl.abs.eventually (eventually_lt_nhds (by simpa using hδ))
  have hright : Tendsto (fun k : ℤ => 1-w k) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℤ => (1:ℝ)) atTop (nhds 1)).sub hr
  have hright' : ∀ᶠ k in atTop, |1-w k| < δ :=
    hright.abs.eventually (eventually_lt_nhds (by simpa using hδ))
  obtain ⟨L,hL⟩ := eventually_atBot.mp hleft
  obtain ⟨R,hR⟩ := eventually_atTop.mp hright'
  refine ⟨min L 0,max R 0,min_le_right _ _,le_max_right _ _,?_,?_⟩
  · intro n; exact hL _ (by omega)
  · intro n; exact hR _ (by omega)

theorem integer_left_tail_indices (L : ℤ) :
    Tendsto (fun n : ℕ => L-(n:ℤ)) atTop atBot := by
  apply tendsto_atBot.mpr
  intro a
  exact eventually_atTop.mpr ⟨(L-a).toNat,fun n hn => by omega⟩

theorem integer_right_tail_indices (R : ℤ) :
    Tendsto (fun n : ℕ => R+(n:ℤ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  exact eventually_atTop.mpr ⟨(a-R).toNat,fun n hn => by omega⟩

/-- One analytic scalar inverse parametrizes both tails of every nearby
stationary square-summable perturbation of an increasing connection.
Only the end-state limits of the reference sequence are required. -/
theorem balanced_entire_two_tail_capture {d h : ℝ}
    (hd : 0 ≤ d) (hh : 0 < h) (hscale : h^2*d=1) {w : ℤ → ℝ}
    (hl : Tendsto w atBot (nhds 0)) (hr : Tendsto w atTop (nhds 1)) :
    ∃ (ψ : ℝ → ℝ) (L R : ℤ) (ε : ℝ),
      AnalyticAt ℝ ψ 0 ∧ ψ 0=0 ∧ L ≤ 0 ∧ 0 ≤ R ∧ 0 < ε ∧
      AnalyticAt ℝ ψ (w L) ∧ AnalyticAt ℝ ψ (1-w R) ∧
      ∀ v : LatticeL2, ‖v‖ < ε →
        (∀ k, lineResidual (1/2) d (fun j => w j+v j) k=0) →
        (∀ n : ℕ, w (L-(n:ℤ))+v (L-(n:ℤ))=
          canonicalRealQ h ((canonicalRealRho h)^n*ψ (w L+v L))) ∧
        (∀ n : ℕ, 1-w (R+(n:ℤ))-v (R+(n:ℤ))=
          canonicalRealQ h ((canonicalRealRho h)^n*ψ (1-w R-v R))) := by
  obtain ⟨ψ,hψ,hψ0,hchart⟩ := canonical_real_tail_chart hd hh hscale
  obtain ⟨r,hrpos,hbound⟩ := Metric.eventually_nhds_iff.mp hchart
  let δ : ℝ := min (r/4) (1/32)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδr : δ ≤ r/4 := min_le_left _ _
  have hδs : δ ≤ 1/32 := min_le_right _ _
  obtain ⟨L,R,hL,hR,hlow,hhigh⟩ := integer_two_tail_cutoffs hl hr hδ
  have hboundaryL : dist (w L) 0 < r := by
    simpa only [Real.dist_eq,sub_zero] using
      (show |w L| < r by have hb := hlow 0; simp only [Nat.cast_zero,sub_zero] at hb; linarith)
  have hboundaryR : dist (1-w R) 0 < r := by
    simpa only [Real.dist_eq,sub_zero] using
      (show |1-w R| < r by have hb := hhigh 0; simp only [Nat.cast_zero,add_zero] at hb; linarith)
  refine ⟨ψ,L,R,δ,hψ,hψ0,hL,hR,hδ,(hbound hboundaryL).1,(hbound hboundaryR).1,?_⟩
  intro v hv hstat
  have hvbound (k : ℤ) : |v k| < δ := by
    have hk : |v k| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using
        (lp.norm_apply_le_norm (by norm_num : (2:ENNReal)≠0) v k)
    exact hk.trans_lt hv
  have hvl := real_l2_sequence_tendsto_cofinite_zero (lp.memℓp v)
  have hpl : Tendsto (fun k => w k+v k) atBot (nhds 0) := by
    simpa using hl.add (hvl.mono_left atBot_le_cofinite)
  have hpr : Tendsto (fun k => 1-w k-v k) atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℤ => (1:ℝ)) atTop (nhds 1)).sub hr).sub
      (hvl.mono_left atTop_le_cofinite)
  have hsmallL (n : ℕ) : |w (L-(n:ℤ))+v (L-(n:ℤ))| < 2*δ :=
    lt_of_le_of_lt (abs_add_le _ _) (by linarith [hlow n,hvbound (L-(n:ℤ))])
  have hsmallR (n : ℕ) : |1-w (R+(n:ℤ))-v (R+(n:ℤ))| < 2*δ := by
    have ht : |1-w (R+(n:ℤ))-v (R+(n:ℤ))| ≤ |1-w (R+(n:ℤ))|+|v (R+(n:ℤ))| := by
      simpa only [sub_eq_add_neg,abs_neg] using
        (abs_add_le (1-w (R+(n:ℤ))) (-v (R+(n:ℤ))))
    exact lt_of_le_of_lt ht (by linarith [hhigh n,hvbound (R+(n:ℤ))])
  have haL : dist (w L+v L) 0 < r := by
    have hb := hsmallL 0
    simp only [Nat.cast_zero,sub_zero] at hb
    simpa only [Real.dist_eq,sub_zero] using (show |w L+v L| < r by linarith)
  have haR : dist (1-w R-v R) 0 < r := by
    have hb := hsmallR 0
    simp only [Nat.cast_zero,add_zero] at hb
    simpa only [Real.dist_eq,sub_zero] using (show |1-w R-v R| < r by linarith)
  constructor
  · apply (hbound haL).2 (fun n : ℕ => w (L-(n:ℤ))+v (L-(n:ℤ)))
    · intro n
      have hb := abs_lt.mp (hsmallL n)
      constructor <;> linarith
    · exact hpl.comp (integer_left_tail_indices L)
    · simp
    · exact stationary_left_halfline hstat L
  · apply (hbound haR).2 (fun n : ℕ => 1-w (R+(n:ℤ))-v (R+(n:ℤ)))
    · intro n
      have hb := abs_lt.mp (hsmallR n)
      constructor <;> linarith
    · exact hpr.comp (integer_right_tail_indices R)
    · simp
    · simpa only [sub_add_eq_sub_sub] using stationary_right_complement_halfline hstat R

open Complex

def complexSequencePair (u : ℤ → ℝ) (j : ℤ) : ℂ × ℂ :=
  ((u j:ℂ),(u (j+1):ℂ))

theorem stationary_complex_pair_step {d h : ℝ} (hd : d ≠ 0)
    (hscale : h^2*d=1) {u : ℤ → ℝ}
    (hstat : ∀ j, lineResidual (1/2) d u j=0) (j : ℤ) :
    spatialMap (1/2) (h:ℂ) (complexSequencePair u j)=complexSequencePair u (j+1) := by
  have he := (stationary_spatial_mesh_encoding hd hscale u (j+1)).mpr (hstat (j+1))
  simpa [complexSequencePair] using he

theorem stationary_complex_pair_iterate {d h : ℝ} (hd : d ≠ 0)
    (hscale : h^2*d=1) {u : ℤ → ℝ}
    (hstat : ∀ j, lineResidual (1/2) d u j=0) (j : ℤ) (k : ℕ) :
    (spatialMap (1/2) (h:ℂ))^[k] (complexSequencePair u j)=
      complexSequencePair u (j+(k:ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,stationary_complex_pair_step hd hscale hstat]
    congr 1
    simp [Nat.cast_add,add_assoc]

theorem unstable_zero_forward_iterate {h : ℝ} (hh : 0 < h) (z : ℂ) (k : ℕ) :
    (spatialMap (1/2) (h:ℂ))^[k] (unstableZero h z)=
      unstableZero h (z/(balancedRho h)^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,unstable_zero_equivariance hh,pow_succ]
    congr 1
    rw [div_div]

/-- The two entire tails are transported to the same pair of consecutive
core sites. Their parameters vary continuously with the square-summable
perturbation, so only the fixed local curve strands are captured. -/
theorem balanced_core_curve_capture_from_ends {d h : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hscale : h^2*d=1) {w : ℤ → ℝ} (hl : Tendsto w atBot (nhds 0)) (hr : Tendsto w atTop (nhds 1)) :
    HasStationaryCurveCapture d w (stableOne h) (unstableZero h) := by
  obtain ⟨ψ,L,R,ε,_,_,hL,hR,hε,hψL,hψR,hcapture⟩ :=
    balanced_entire_two_tail_capture hd.le hh hscale hl hr
  let K : ℕ := (R-L+1).toNat
  have hK : (K:ℤ)=R-L+1 := by dsimp [K]; omega
  let σ : LatticeL2 → ℂ := fun x => (ψ (1-w R-x R):ℂ)
  let τ : LatticeL2 → ℂ := fun x => (ψ (w L+x L):ℂ)/(balancedRho h)^K
  have hargL : Tendsto (fun x : LatticeL2 => w L+x L) (nhds 0) (nhds (w L)) := by
    have hc : ContinuousAt (fun _ : LatticeL2 => w L) 0 := continuousAt_const
    have he := (hc.add
      (lp.evalCLM ℝ (fun _ : ℤ => ℝ) 2 L).continuous.continuousAt).tendsto
    convert he using 1 <;> first | (ext x; rfl) | simp
  have hargR : Tendsto (fun x : LatticeL2 => 1-w R-x R) (nhds 0) (nhds (1-w R)) := by
    have hc : ContinuousAt (fun _ : LatticeL2 => 1-w R) 0 := continuousAt_const
    have he := (hc.sub
      (lp.evalCLM ℝ (fun _ : ℤ => ℝ) 2 R).continuous.continuousAt).tendsto
    convert he using 1 <;> first | (ext x; rfl) | simp
  have hσ : ContinuousAt σ 0 := by
    have he := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hψR.continuousAt.tendsto.comp hargR)
    change Tendsto σ (nhds 0) (nhds (σ 0))
    convert he using 1 <;> first | (ext x; rfl) | simp [σ]
  have hτ : ContinuousAt τ 0 := by
    have he := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hψL.continuousAt.tendsto.comp hargL)
    have he' := he.div_const ((balancedRho h)^K)
    simpa [τ,ContinuousAt] using he'
  refine ⟨R,ε,σ,τ,hε,hσ,hτ,?_⟩
  intro x hx hstat
  obtain ⟨hleft,hright⟩ := hcapture x hx hstat
  have hq (t : ℝ) : canonicalQ h (t:ℂ)=(canonicalRealQ h t:ℂ) :=
    canonical_q_real_coe h t
  have hqρ (t : ℝ) : canonicalQ h (balancedRho h*(t:ℂ))=
      (canonicalRealQ h (canonicalRealRho h*t):ℂ) := by
    change canonicalQ h ((canonicalRealRho h:ℂ)*(t:ℂ))=_
    rw [← Complex.ofReal_mul,hq]
  have hl0 := hleft 0
  have hl1 := hleft 1
  have hr0 := hright 0
  have hr1 := hright 1
  simp only [Nat.cast_zero,sub_zero,pow_zero,one_mul] at hl0
  simp only [Nat.cast_one,pow_one] at hl1
  simp only [Nat.cast_zero,add_zero,pow_zero,one_mul] at hr0
  simp only [Nat.cast_one,pow_one] at hr1
  have hrightPair : complexSequencePair (fun j => w j+x j) R=stableOne h (σ x) := by
    apply Prod.ext
    · change ((w R+x R:ℝ):ℂ)=1-canonicalQ h (ψ (1-w R-x R):ℂ)
      rw [hq]
      have he := congrArg Complex.ofReal hr0
      push_cast at he ⊢
      linear_combination -he
    · change ((w (R+1)+x (R+1):ℝ):ℂ)=
        1-canonicalQ h (balancedRho h*(ψ (1-w R-x R):ℂ))
      rw [hqρ]
      have he := congrArg Complex.ofReal hr1
      push_cast at he ⊢
      linear_combination -he
  have hleftPair : complexSequencePair (fun j => w j+x j) (L-1)=
      unstableZero h (ψ (w L+x L):ℂ) := by
    apply Prod.ext
    · change ((w (L-1)+x (L-1):ℝ):ℂ)=canonicalQ h
        (balancedRho h*(ψ (w L+x L):ℂ))
      rw [hqρ]
      exact congrArg Complex.ofReal hl1
    · change ((w ((L-1)+1)+x ((L-1)+1):ℝ):ℂ)=canonicalQ h (ψ (w L+x L):ℂ)
      simpa only [sub_add_cancel,hq] using congrArg Complex.ofReal hl0
  refine ⟨hrightPair,?_⟩
  have he := stationary_complex_pair_iterate (ne_of_gt hd) hscale hstat (L-1) K
  have hj : (L-1)+(K:ℤ)=R := by omega
  rw [hj,hleftPair,unstable_zero_forward_iterate hh] at he
  exact he.symm

theorem balanced_core_curve_capture {d h : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hscale : h^2*d=1) {w : ℤ → ℝ} (hw : IncreasingFront (1/2) d w) :
    HasStationaryCurveCapture d w (stableOne h) (unstableZero h) :=
  balanced_core_curve_capture_from_ends hd hh hscale hw.2.2.2.1 hw.2.2.2.2

end Pinning
