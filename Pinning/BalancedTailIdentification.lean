import Pinning.BalancedEntireSeparatrices
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Max

set_option autoImplicit false
noncomputable section
namespace Pinning

open Filter
open scoped Topology
open Pinning.Lattice

/-- A decaying sequence with one positive value attains a positive maximum. -/
theorem positive_decaying_nat_argmax {w : ℕ → ℝ}
    (hl : Tendsto w atTop (nhds 0)) {k : ℕ} (hk : 0 < w k) :
    ∃ j : ℕ, 0 < w j ∧ ∀ i, w i ≤ w j := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hl.eventually (eventually_lt_nhds hk))
  let A := Finset.range (max k N + 1)
  have hkA : k ∈ A := Finset.mem_range.mpr (by omega)
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image A w ⟨k, hkA⟩
  refine ⟨j, hk.trans_le (hm k hkA), fun i => ?_⟩
  by_cases hi : i < max k N + 1
  · exact hm i (Finset.mem_range.mpr hi)
  · exact (hN i (by omega)).le.trans (hm k hkA)

def halfLineResidual (reaction : ℝ → ℝ) (d : ℝ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  d * (w (n+1) - 2*w n + w (n-1)) + reaction (w n)

/-- Comparison for stationary tails in an interval where the reaction
is strictly decreasing. Neither summable tails nor a stable manifold
is supplied as an input. -/
theorem decaying_stationary_tail_comparison {reaction : ℝ → ℝ} {d : ℝ}
    (hd : 0 ≤ d) {J : Set ℝ} (hanti : StrictAntiOn reaction J)
    {u v : ℕ → ℝ} (hu : ∀ n, u n ∈ J) (hv : ∀ n, v n ∈ J)
    (huv : Tendsto (fun n => u n-v n) atTop (nhds 0))
    (hboundary : u 0 ≤ v 0)
    (hustat : ∀ n, 0 < n → halfLineResidual reaction d u n=0)
    (hvstat : ∀ n, 0 < n → halfLineResidual reaction d v n=0) :
    ∀ n, u n ≤ v n := by
  intro k
  by_contra hk
  have hkpos : 0 < u k-v k := by linarith
  obtain ⟨j, hj, hm⟩ := positive_decaying_nat_argmax huv hkpos
  have hjpos : 0 < j := by
    by_contra h
    have he : j=0 := by omega
    subst j
    linarith
  have hreaction : reaction (u j)-reaction (v j) < 0 := by
    exact sub_neg.mpr (hanti (hv j) (hu j) (by linarith))
  have hlap : d*((u (j+1)-2*u j+u (j-1))-
      (v (j+1)-2*v j+v (j-1))) ≤ 0 := by
    exact mul_nonpos_of_nonneg_of_nonpos hd (by linarith [hm (j+1), hm (j-1)])
  have hs := hustat j hjpos
  have ht := hvstat j hjpos
  dsimp only [halfLineResidual] at hs ht
  nlinarith

theorem decaying_stationary_tail_unique {reaction : ℝ → ℝ} {d : ℝ}
    (hd : 0 ≤ d) {J : Set ℝ} (hanti : StrictAntiOn reaction J)
    {u v : ℕ → ℝ} (hu : ∀ n, u n ∈ J) (hv : ∀ n, v n ∈ J)
    (hul : Tendsto u atTop (nhds 0)) (hvl : Tendsto v atTop (nhds 0))
    (hboundary : u 0=v 0)
    (hustat : ∀ n, 0 < n → halfLineResidual reaction d u n=0)
    (hvstat : ∀ n, 0 < n → halfLineResidual reaction d v n=0) : u=v := by
  have huv : Tendsto (fun n => u n-v n) atTop (nhds 0) := by
    simpa using hul.sub hvl
  have hvu : Tendsto (fun n => v n-u n) atTop (nhds 0) := by
    simpa using hvl.sub hul
  funext n
  exact le_antisymm
    (decaying_stationary_tail_comparison hd hanti hu hv huv hboundary.le hustat hvstat n)
    (decaying_stationary_tail_comparison hd hanti hv hu hvu hboundary.symm.le hvstat hustat n)

theorem balanced_cubic_small_strictAnti :
    StrictAntiOn (f (1/2)) (Set.Icc (-(1/8)) (1/8)) := by
  intro x hx y hy hxy
  have hq : 0 < 1/2-3/2*(x+y)+(x^2+x*y+y^2) := by
    have hsq : 0 ≤ x^2+x*y+y^2 := by
      nlinarith [sq_nonneg (x+y), sq_nonneg x, sq_nonneg y]
    nlinarith [hx.2, hy.2]
  have he : f (1/2) x-f (1/2) y =
      (y-x)*(1/2-3/2*(x+y)+(x^2+x*y+y^2)) := by
    unfold f
    ring
  have hp := mul_pos (sub_pos.mpr hxy) hq
  linarith

/-- The actual balanced cubic specialization, usable for identification
of the entire sampled tail with any sufficiently small stationary tail. -/
theorem balanced_small_stationary_tail_unique {d : ℝ} (hd : 0 ≤ d)
    {u v : ℕ → ℝ}
    (hu : ∀ n, u n ∈ Set.Icc (-(1/8)) (1/8))
    (hv : ∀ n, v n ∈ Set.Icc (-(1/8)) (1/8))
    (hul : Tendsto u atTop (nhds 0)) (hvl : Tendsto v atTop (nhds 0))
    (hboundary : u 0=v 0)
    (hustat : ∀ n, 0 < n → halfLineResidual (f (1/2)) d u n=0)
    (hvstat : ∀ n, 0 < n → halfLineResidual (f (1/2)) d v n=0) : u=v := by
  exact decaying_stationary_tail_unique hd balanced_cubic_small_strictAnti
    hu hv hul hvl hboundary hustat hvstat

/-- A locally invertible analytic scalar sampler parametrizes every small
decaying stationary tail. The nonlinear recurrence and its whole tail,
not just the boundary pair, are part of the conclusion. -/
theorem local_tail_existence_uniqueness {q : ℝ → ℝ} {d ρ : ℝ}
    (hd : 0 ≤ d) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hq : AnalyticAt ℝ q 0) (hder : deriv q 0 ≠ 0) (hq0 : q 0=0)
    (hrec : ∀ x : ℝ,
      d*(q (ρ*x)-2*q x+q (x/ρ))+f (1/2) (q x)=0) :
    ∃ ψ : ℝ → ℝ, AnalyticAt ℝ ψ 0 ∧ ψ 0=0 ∧
      ∀ᶠ α in nhds 0, AnalyticAt ℝ ψ α ∧
        let v := fun n : ℕ => q (ρ^n*ψ α)
        (∀ n, v n ∈ Set.Icc (-(1/8)) (1/8)) ∧ Tendsto v atTop (nhds 0) ∧ v 0=α ∧
        (∀ n, 0 < n → halfLineResidual (f (1/2)) d v n=0) ∧
        ∀ u : ℕ → ℝ, (∀ n, u n ∈ Set.Icc (-(1/8)) (1/8)) →
          Tendsto u atTop (nhds 0) → u 0=α →
          (∀ n, 0 < n → halfLineResidual (f (1/2)) d u n=0) → u=v := by
  let ψ := hq.hasStrictDerivAt.localInverse q (deriv q 0) 0 hder
  have hψa : AnalyticAt ℝ ψ 0 := by
    simpa only [hq0] using hq.analyticAt_localInverse hder
  have hψ0 : ψ 0=0 := by
    have he : ψ (q 0)=0 := HasStrictFDerivAt.localInverse_apply_image ..
    simpa only [hq0] using he
  have hright : ∀ᶠ α in nhds 0, q (ψ α)=α := by
    simpa only [hq0] using hq.hasStrictDerivAt.eventually_right_inverse hder
  have hsmall : ∀ᶠ x in nhds 0, q x ∈ Set.Ioo (-(1/8)) (1/8) := by
    apply hq.continuousAt.eventually
    apply IsOpen.mem_nhds isOpen_Ioo
    simp only [hq0, Set.mem_Ioo]
    norm_num
  obtain ⟨r, hr, hbound⟩ := Metric.eventually_nhds_iff.mp hsmall
  have hψsmall : ∀ᶠ α in nhds 0, |ψ α| < r := by
    have he := hψa.continuousAt.abs.eventually
      (eventually_lt_nhds (show |ψ 0| < r by simpa [hψ0] using hr))
    exact he
  refine ⟨ψ, hψa, hψ0, ?_⟩
  filter_upwards [hright, hψsmall, hψa.eventually_analyticAt] with α hα hαsmall hαa
  refine ⟨hαa, ?_⟩
  let v : ℕ → ℝ := fun k => q (ρ^k*ψ α)
  have harg : ∀ k : ℕ, |ρ^k*ψ α| < r := by
    intro k
    calc
      |ρ^k*ψ α| = ρ^k*|ψ α| := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hρ0.le _)]
      _ ≤ 1*|ψ α| := mul_le_mul_of_nonneg_right
        (pow_le_one₀ hρ0.le hρ1.le) (abs_nonneg _)
      _ < r := by simpa using hαsmall
  have hv : ∀ k, v k ∈ Set.Icc (-(1/8)) (1/8) := by
    intro k
    have he : q (ρ^k*ψ α) ∈ Set.Ioo (-(1/8)) (1/8) :=
      hbound (by simpa [Real.dist_eq] using harg k)
    exact ⟨he.1.le, he.2.le⟩
  have hvl : Tendsto v atTop (nhds 0) := by
    have hp : Tendsto (fun k : ℕ => ρ^k*ψ α) atTop (nhds 0) := by
      have hnorm : ‖ρ‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hρ0] using hρ1
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm).mul_const (ψ α)
    simpa only [v, Function.comp_def, hq0] using hq.continuousAt.tendsto.comp hp
  have hvstat : ∀ k, 0 < k → halfLineResidual (f (1/2)) d v k=0 := by
    intro k hk
    have he := hrec (ρ^k*ψ α)
    have hsucc : ρ*(ρ^k*ψ α)=ρ^(k+1)*ψ α := by rw [pow_succ]; ring
    have hpow : ρ^k=ρ^(k-1)*ρ := by
      rw [← pow_succ]
      congr 1
      omega
    have hpred : (ρ^k*ψ α)/ρ=ρ^(k-1)*ψ α := by
      rw [hpow]
      field_simp
    rw [hsucc, hpred] at he
    exact he
  refine ⟨hv,hvl,by simpa [v] using hα,hvstat,?_⟩
  intro u hu hul hu0 hustat
  exact balanced_small_stationary_tail_unique hd hu hv hul hvl
    (by simpa only [v,pow_zero,one_mul,hα] using hu0) hustat hvstat

theorem stationary_tail_parameterization {q : ℝ → ℝ} {d ρ : ℝ}
    (hd : 0 ≤ d) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hq : AnalyticAt ℝ q 0) (hder : deriv q 0 ≠ 0) (hq0 : q 0=0)
    (hrec : ∀ x : ℝ,
      d*(q (ρ*x)-2*q x+q (x/ρ))+f (1/2) (q x)=0) :
    ∃ ψ : ℝ → ℝ, AnalyticAt ℝ ψ 0 ∧ ψ 0=0 ∧
      ∀ᶠ α in nhds 0, AnalyticAt ℝ ψ α ∧
        ∀ u : ℕ → ℝ,
          (∀ n, u n ∈ Set.Icc (-(1/8)) (1/8)) →
          Tendsto u atTop (nhds 0) → u 0=α →
          (∀ n, 0 < n → halfLineResidual (f (1/2)) d u n=0) →
          ∀ n, u n=q (ρ^n*ψ α) := by
  obtain ⟨ψ,hψ,h0,he⟩ := local_tail_existence_uniqueness hd hρ0 hρ1 hq hder hq0 hrec
  refine ⟨ψ,hψ,h0,?_⟩
  filter_upwards [he] with α hα
  exact ⟨hα.1,fun u hu hul hu0 hustat n => congrFun (hα.2.2.2.2.2 u hu hul hu0 hustat) n⟩

open Complex
open Pinning.Series

def canonicalRealQ (h x : ℝ) : ℝ := (canonicalQ h (x:ℂ)).re

def canonicalRealRho (h : ℝ) : ℝ := Real.exp (-characteristicExponent h)

theorem canonical_real_q_zero {h : ℝ} (hh : 0 < h) : canonicalRealQ h 0=0 := by
  simp [canonicalRealQ, canonical_q_zero hh]

theorem canonical_real_rho_bounds {h : ℝ} (hh : 0 < h) :
    0 < canonicalRealRho h ∧ canonicalRealRho h < 1 := by
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by
    have hp := characteristic_exponent_pos hh
    linarith)⟩

theorem canonical_real_q_recurrence {d h : ℝ} (hh : 0 < h)
    (hscale : h^2*d=1) (x : ℝ) :
    d*(canonicalRealQ h (canonicalRealRho h*x)-2*canonicalRealQ h x+
      canonicalRealQ h (x/canonicalRealRho h))+
      f (1/2) (canonicalRealQ h x)=0 := by
  have he := canonical_q_recurrence hh (x:ℂ)
  change canonicalQ h ((x:ℂ)/(canonicalRealRho h:ℂ)) =
    2*canonicalQ h (x:ℂ)-canonicalQ h ((canonicalRealRho h:ℂ)*(x:ℂ))-
      (h:ℂ)^2*complexCubic (1/2) (canonicalQ h (x:ℂ)) at he
  rw [← Complex.ofReal_div, ← Complex.ofReal_mul] at he
  rw [canonical_q_real_coe h (x/canonicalRealRho h), canonical_q_real_coe h x,
    canonical_q_real_coe h (canonicalRealRho h*x)] at he
  have hr : canonicalRealQ h (x/canonicalRealRho h) =
      2*canonicalRealQ h x-canonicalRealQ h (canonicalRealRho h*x)-
        h^2*f (1/2) (canonicalRealQ h x) := by
    unfold complexCubic at he
    apply Complex.ofReal_injective
    unfold canonicalRealQ f
    push_cast
    simpa only [Complex.ofReal_div,Complex.ofReal_mul] using he
  rw [hr]
  calc
    d*(canonicalRealQ h (canonicalRealRho h*x)-2*canonicalRealQ h x+
      (2*canonicalRealQ h x-canonicalRealQ h (canonicalRealRho h*x)-
        h^2*f (1/2) (canonicalRealQ h x)))+f (1/2) (canonicalRealQ h x)
      = -(h^2*d)*f (1/2) (canonicalRealQ h x)+f (1/2) (canonicalRealQ h x) := by ring
    _ = 0 := by rw [hscale]; ring

/-- Full identification of the actual entire sampler with every sufficiently
small real stationary tail, using only a local analytic inverse and the
discrete maximum principle. -/
theorem canonical_real_tail_chart {d h : ℝ} (hd : 0 ≤ d) (hh : 0 < h)
    (hscale : h^2*d=1) :
    ∃ ψ : ℝ → ℝ, AnalyticAt ℝ ψ 0 ∧ ψ 0=0 ∧
      ∀ᶠ α in nhds 0, AnalyticAt ℝ ψ α ∧
        ∀ u : ℕ → ℝ,
          (∀ n, u n ∈ Set.Icc (-(1/8)) (1/8)) →
          Tendsto u atTop (nhds 0) → u 0=α →
          (∀ n, 0 < n → halfLineResidual (f (1/2)) d u n=0) →
          ∀ n, u n=canonicalRealQ h ((canonicalRealRho h)^n*ψ α) := by
  apply stationary_tail_parameterization hd
    (canonical_real_rho_bounds hh).1 (canonical_real_rho_bounds hh).2
    (canonical_q_real_analytic hh 0)
  · rw [(canonical_q_real_derivative_zero hh).deriv]
    norm_num
  · exact canonical_real_q_zero hh
  · exact canonical_real_q_recurrence hh hscale

end Pinning
