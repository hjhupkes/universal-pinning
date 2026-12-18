import Pinning.BalancedFrontTailCapture

set_option autoImplicit false
noncomputable section
namespace Pinning

open Pinning.Lattice Filter Complex

/-- At any two cutoffs in the small-tail neighborhoods, the two parameters give the
same pair of lattice sites after precisely R-L+1 steps. -/
theorem arbitrary_tail_cutoffs {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (hs : h^2*d=1) :
    ∃ (ψ : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ ε ≤ 1/8 ∧
      ∀ (u : ℤ → ℝ) (L R : ℤ), L ≤ R →
      Tendsto u atBot (nhds 0) → Tendsto u atTop (nhds 1) →
      (∀ j, lineResidual (1/2) d u j=0) →
      (∀ n : ℕ, |u (L-n)| < ε ∧ |1-u (R+n)| < ε) →
      complexSequencePair u R = stableOne h (ψ (1-u R)) ∧
      complexSequencePair u R = unstableZero h ((ψ (u L):ℂ)/(balancedRho h)^(R-L+1).toNat) := by
  obtain ⟨ψ,_,_,he⟩ := canonical_real_tail_chart hd.le hh hs
  obtain ⟨r,hr,hchart⟩ := Metric.eventually_nhds_iff.mp he
  let ε := min r (1/8)
  have he₁ : ε ≤ r := min_le_left _ _
  have he₂ : ε ≤ 1/8 := min_le_right _ _
  refine ⟨ψ,ε,lt_min hr (by norm_num),he₂,?_⟩
  intro u L R hLR hl hr' hstat hsmall
  have ha := hsmall 0
  simp at ha
  have left := (hchart (by simpa [Real.dist_eq] using ha.1.trans_le he₁)).2
    (fun n : ℕ => u (L-n)) (fun n => abs_le.mp ((hsmall n).1.le.trans he₂))
    (hl.comp (integer_left_tail_indices L)) (by simp) (stationary_left_halfline hstat L)
  have hlim : Tendsto (fun j => 1-u j) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hr'
  have right := (hchart (by simpa [Real.dist_eq] using ha.2.trans_le he₁)).2
    (fun n : ℕ => 1-u (R+n)) (fun n => abs_le.mp ((hsmall n).2.le.trans he₂))
    (hlim.comp (integer_right_tail_indices R)) (by simp) (stationary_right_complement_halfline hstat R)
  have hl₀ := left 0
  have hl₁ := left 1
  have hr₀ := right 0
  have hr₁ := right 1
  simp only [Nat.cast_zero,sub_zero,add_zero,pow_zero,one_mul,Nat.cast_one,pow_one] at hl₀ hl₁ hr₀ hr₁
  have hq (t : ℝ) : canonicalQ h (t:ℂ)=(canonicalRealQ h t:ℂ) :=
    canonical_q_real_coe h t
  have qρ (t : ℝ) : canonicalQ h (balancedRho h*(t:ℂ))=
      (canonicalRealQ h (canonicalRealRho h*t):ℂ) := by
    change canonicalQ h ((canonicalRealRho h:ℂ)*(t:ℂ))=_
    rw [← Complex.ofReal_mul,hq]
  constructor
  · apply Prod.ext
    · change (u R:ℂ)=1-canonicalQ h (ψ (1-u R):ℂ)
      rw [hq]
      have e := congrArg Complex.ofReal hr₀
      push_cast at e ⊢
      linear_combination -e
    · change (u (R+1):ℂ)=1-canonicalQ h (balancedRho h*(ψ (1-u R):ℂ))
      rw [qρ]
      have e := congrArg Complex.ofReal hr₁
      push_cast at e ⊢
      linear_combination -e
  · have hleft : complexSequencePair u (L-1) = unstableZero h (ψ (u L):ℂ) := by
      apply Prod.ext
      · change (u (L-1):ℂ)=canonicalQ h (balancedRho h*(ψ (u L):ℂ))
        rw [qρ]; exact_mod_cast hl₁
      · change (u ((L-1)+1):ℂ)=canonicalQ h (ψ (u L):ℂ)
        rw [sub_add_cancel,hq]; exact_mod_cast hl₀
    have H := stationary_complex_pair_iterate hd.ne' hs hstat (L-1) (R-L+1).toNat
    rw [show L-1+((R-L+1).toNat:ℤ)=R by omega,hleft,unstable_zero_forward_iterate hh] at H
    exact H.symm

theorem accumulating_stationary_germ {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (hs : h^2*d=1)
    {w : ℤ → ℝ} (hl : Tendsto w atBot (nhds 0)) (hr : Tendsto w atTop (nhds 1))
    (hstat : ∀ i, lineResidual (1/2) d w i=0)
    {v : ℕ → LatticeL2} (hlim : Tendsto v atTop (nhds 0)) (hn : ∀ j, v j ≠ 0)
    (hv : ∀ j i, lineResidual (1/2) d (fun k => w k+v j k) i=0) :
    ∃ s t, curveGermCoincidence (stableOne h) (unstableZero h) s t := by
  by_contra! hno
  have hS : AnalyticOnNhd ℂ (stableOne h) Set.univ := fun z _ => (stable_one_entire hh).analyticAt z
  have hT : AnalyticOnNhd ℂ (unstableZero h) Set.univ := fun z _ => (unstable_zero_entire hh).analyticAt z
  obtain ⟨r,hr',hi⟩ := stationary_isolation_of_curve_capture hd hstat hS
    (regular_curve_charts_of_immersion hS hT (unstable_zero_immersion hh)) hno
    (balanced_core_curve_capture_from_ends hd hh hs hl hr)
  obtain ⟨j,hj⟩ := (hlim.norm.eventually (eventually_lt_nhds (by simpa using hr' : ‖(0:LatticeL2)‖ < r))).exists
  exact hn j (hi _ hj (hv j))

end Pinning
