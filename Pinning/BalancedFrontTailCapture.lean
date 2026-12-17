import Pinning.BalancedCanonicalTailChart

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace Pinning
open Pinning.Lattice

theorem stationary_left_halfline {d : ℝ} {u : ℤ → ℝ}
    (hstat : ∀ k, lineResidual (1/2) d u k=0) (L : ℤ) :
    ∀ n : ℕ, 0 < n →
      halfLineResidual (f (1/2)) d (fun m => u (L-(m:ℤ))) n=0 := by
  intro n hn
  have hs : L-((n+1:ℕ):ℤ)=(L-(n:ℤ))-1 := by omega
  have hp : L-((n-1:ℕ):ℤ)=(L-(n:ℤ))+1 := by omega
  have he := hstat (L-(n:ℤ))
  dsimp only [lineResidual,ray] at he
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
  dsimp only [lineResidual,ray] at he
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

end Pinning
