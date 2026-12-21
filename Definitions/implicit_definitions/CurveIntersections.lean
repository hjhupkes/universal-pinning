import Pinning.PinningAudit
import Pinning.BalancedFrontTailCapture

set_option autoImplicit false
namespace Pinning.DefinitionChecks

open Filter Pinning.Lattice

/- Sections 4.2 and 4.3. Coincidence, local coordinates and tail parameters. -/

theorem local_coincidence (S T : ℂ → ℂ × ℂ) (s t : ℂ) :
    curveGermCoincidence S T s t ↔
      ∃ H : ℂ → ℂ, AnalyticAt ℂ H s ∧ H s = t ∧ ∀ᶠ z in nhds s, S z = T (H z) :=
  Iff.rfl

/-- The paper takes the union of open sets admitting a holomorphic transition.
    Injectivity of T lets us use the transition on the entire overlap. -/
theorem overlap_domain (S T : ℂ → ℂ × ℂ) (hT : Function.Injective T) (s : ℂ) :
    s ∈ curveOverlapDomain S T ↔
      ∃ (V : Set ℂ) (H : ℂ → ℂ), IsOpen V ∧ s ∈ V ∧ AnalyticOnNhd ℂ H V ∧
        ∀ z ∈ V, S z = T (H z) := by
  constructor
  · intro hs
    exact ⟨curveOverlapDomain S T, curveOverlapTransition S T,
      curve_overlap_domain_open S T, hs, curve_overlap_transition_analytic hT,
      fun _ hz => curve_germ_coincidence_value (curve_overlap_transition_spec hz)⟩
  · rintro ⟨V, H, ho, hs, ha, he⟩
    refine ⟨H s, H, ha s hs, rfl, ?_⟩
    filter_upwards [ho.mem_nhds hs] with z hz
    exact he z hz

theorem reciprocal_transition (U : Set ℂ) (H : ℂ → ℂ) (s : ℂ) :
    (s ∈ U → reciprocalExtension U H s = (H s)⁻¹) ∧
    (s ∉ U → reciprocalExtension U H s = 0) := by
  constructor <;> intro h <;> simp [reciprocalExtension, h]

/-- At the boundary site n = 0, the local tail formula in Lemma 4.5
    identifies the parameter map as a local right inverse of Q. -/
theorem local_tail_inverse {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (hs : h^2*d = 1) :
    ∃ ψ : ℝ → ℝ, AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧
      ∀ᶠ x in nhds (0:ℝ), canonicalRealQ h (ψ x) = x := by
  have hder : deriv (canonicalRealQ h) 0 ≠ 0 := by
    unfold canonicalRealQ
    rw [(canonical_q_real_derivative_zero hh).deriv]
    norm_num
  obtain ⟨ψ, ha, hz, hchart⟩ := local_tail_existence_uniqueness hd.le
    (canonical_real_rho_bounds hh).1 (canonical_real_rho_bounds hh).2
    (canonical_q_real_analytic hh 0) hder (canonical_real_q_zero hh)
    (canonical_real_q_recurrence hh hs)
  refine ⟨ψ, ha, hz, ?_⟩
  filter_upwards [hchart] with x hx
  simpa [canonicalRealQ] using hx.2.2.2.1

theorem two_tails {u : ℤ → ℝ} (hl : Tendsto u atBot (nhds 0))
    (hr : Tendsto u atTop (nhds 1)) (L R : ℤ) :
    Tendsto (fun n : ℕ => u (L-(n:ℤ))) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => 1-u (R+(n:ℤ))) atTop (nhds 0) := by
  refine ⟨hl.comp (integer_left_tail_indices L), ?_⟩
  simpa [Function.comp_def] using
    (tendsto_const_nhds (x := (1:ℝ))).sub (hr.comp (integer_right_tail_indices R))

theorem local_intersection_parameters (d : ℝ) (u : ℤ → ℝ) (S T : ℂ → ℂ × ℂ) :
    HasStationaryCurveCapture d u S T ↔
      ∃ (j : ℤ) (ε : ℝ) (σ τ : LatticeL2 → ℂ), 0 < ε ∧
        ContinuousAt σ 0 ∧ ContinuousAt τ 0 ∧
        ∀ w : LatticeL2, ‖w‖ < ε →
          (∀ i, lineResidual (1/2) d (fun k => u k + w k) i = 0) →
          complexSequencePair (fun k => u k + w k) j = S (σ w) ∧
          complexSequencePair (fun k => u k + w k) j = T (τ w) :=
  Iff.rfl

#check_certificate Pinning.DefinitionChecks.local_coincidence
#check_certificate Pinning.DefinitionChecks.overlap_domain
#check_certificate Pinning.DefinitionChecks.reciprocal_transition
#check_certificate Pinning.DefinitionChecks.local_tail_inverse
#check_certificate Pinning.DefinitionChecks.two_tails
#check_certificate Pinning.DefinitionChecks.local_intersection_parameters

end Pinning.DefinitionChecks
