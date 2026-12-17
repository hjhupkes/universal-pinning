import Pinning.BalancedEntireSeparatrices
import Pinning.BalancedTailIdentification

set_option autoImplicit false
noncomputable section
open Filter Complex
open scoped Topology
namespace Pinning
open Pinning.Lattice Pinning.Series.Section2

def canonicalRealQ (h x : ℝ) : ℝ := (canonicalQ h (x:ℂ)).re

def canonicalRealRho (h : ℝ) : ℝ := Real.exp (-paperDelta h)

theorem canonical_real_q_zero {h : ℝ} (hh : 0 < h) : canonicalRealQ h 0=0 := by
  simp [canonicalRealQ, canonical_q_zero hh]

theorem canonical_real_rho_bounds {h : ℝ} (hh : 0 < h) :
    0 < canonicalRealRho h ∧ canonicalRealRho h < 1 := by
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by
    have hp := paper_delta_pos hh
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
