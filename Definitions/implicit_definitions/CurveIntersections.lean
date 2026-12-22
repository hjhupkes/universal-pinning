import Pinning.PinningAudit
import Pinning.BalancedFrontTailCapture

set_option autoImplicit false
namespace Pinning.DefinitionChecks

open Filter Pinning.Lattice

/-
Manuscript, Section 4.2

We collect all parameters $s$ at which the curves coincide locally in the set
\begin{equation}\label{eq:overlap-set}
 U:=\bigcup\big\{V\subset\C\text{ open}:
 S|_V=T\circ \hol_V\text{ for some holomorphic }\hol_V:V\to\C\big\}.
\end{equation}

Set $J=1/\hol$ on $U$ and $J=0$ elsewhere.

Manuscript, Section 4.3

We write $\psi$ for the local real-analytic inverse of the power series $Q$ from~\eqref{eq:power:series} at zero, which exists since $Q'(0)=q_1= 1$.

\[
 (v_{-1},v_0)=T(\psi(\nu)),\qquad v_{-i}=Q(\rho^i\psi(\nu)),\quad i\geq0
 .
\]

\begin{equation}\label{eq:captured-tails}
 u_{L-i}=Q(\rho^i\psi(u_L)),\qquad
 1-u_{R+i}=Q(\rho^i\psi(1-u_R)),\qquad i\geq0.
\end{equation}

Writing $M=R-L+1$, we obtain from \eqref{eq:core-pair}
\[
 S(s_j)=(u^{(j)}_R,u^{(j)}_{R+1})=T(t_j),\qquad
 s_j=\psi(1-u^{(j)}_R),\quad t_j=\rho^{-M}\psi(u^{(j)}_L).
\]
-/

theorem local_coincidence (S T : ℂ → ℂ × ℂ) (s t : ℂ) :
    curveGermCoincidence S T s t ↔
      ∃ H : ℂ → ℂ, AnalyticAt ℂ H s ∧ H s = t ∧ ∀ᶠ z in nhds s, S z = T (H z) :=
  Iff.rfl

/-- Lean uses H for the holomorphic map θ_V on V. Injectivity of T lets us
    choose the transition θ on all of U as in Lemma 4.3. -/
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

/-- At i = 0 the formula in Lemma 4.5 gives Q(ψ(ν)) = ν. -/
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
