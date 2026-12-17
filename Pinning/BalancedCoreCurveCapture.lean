import Pinning.BalancedMinimizerIsolation
import Pinning.BalancedFrontTailCapture

set_option autoImplicit false
noncomputable section
open Complex Filter
open scoped Topology
namespace Pinning
open Pinning.Lattice

def complexSequencePair (u : ℤ → ℝ) (j : ℤ) : ℂ × ℂ :=
  ((u j:ℂ),(u (j+1):ℂ))

theorem stationary_complex_pair_step {d h : ℝ} (hd : d ≠ 0)
    (hscale : h^2*d=1) {u : ℤ → ℝ}
    (hstat : ∀ j, lineResidual (1/2) d u j=0) (j : ℤ) :
    spatialMap (1/2) (h:ℂ) (complexSequencePair u j)=complexSequencePair u (j+1) := by
  have he := (stationary_spatial_note_encoding hd hscale u (j+1)).mpr (hstat (j+1))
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