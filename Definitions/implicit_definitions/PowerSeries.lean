import Pinning.PinningAudit
import Pinning.BalancedEntireSeparatrices

set_option autoImplicit false
namespace Pinning.DefinitionChecks

open Filter Pinning.Lattice Pinning.Series

/-
Manuscript, Section 4.1

\begin{equation}\label{eq:power:series}
 Q(t)=\sum_{k\geq1}q_k t^k,\qquad q_1=1,\quad t\in\C.
\end{equation}

Matching coefficients in the second component of $F T(t)=T(\rho^{-1}t)$
and using \eqref{eq:parameters}, we obtain
\begin{equation}\label{eq:recurrence}
 q_k=\beta_k\left([q^3]_k-\frac32[q^2]_k\right),\qquad
 \beta_k=\frac{2(\cosh\delta-1)}{\cosh(k\delta)-\cosh\delta}>0,
 \qquad k\geq2,
\end{equation}
where
\[
 [q^m]_k:=[t^k]Q(t)^m
 =\sum_{\substack{j_1,\ldots,j_m\geq1\\j_1+\cdots+j_m=k}}
 q_{j_1}\cdots q_{j_m}.
\]

Lean stores the coefficients before inserting the alternating signs.
For k ≥ 2, multiplier is the reciprocal of βₖ.
-/

theorem power_series (h : ℝ) (t : ℂ) :
    canonicalQ h t =
      ∑' k : ℕ, (-1 : ℂ)^(k-1) * (coefficients (characteristicExponent h) k : ℂ) * t^k :=
  rfl

theorem convolution_coefficients (a : ℕ → ℝ) (k : ℕ) :
    pair a k = (∑ j ∈ Finset.range (k-1), a (j+1) * a (k-1-j)) ∧
    triple a k = (∑ j ∈ Finset.range (k-1), a (j+1) * pair a (k-1-j)) :=
  ⟨rfl, rfl⟩

theorem coefficient_recurrence {δ : ℝ} (hδ : 0 < δ) :
    let a := coefficients δ
    a 0 = 0 ∧ a 1 = 1 ∧ ∀ k : ℕ, 2 ≤ k →
      a k = (2 * (Real.cosh δ - 1) / (Real.cosh (δ*k) - Real.cosh δ)) *
        (triple a k + 3/2 * pair a k) := by
  intro a
  have ha : IsCoefficientSequence δ a := coefficients_satisfy_recurrence hδ
  refine ⟨ha.zero, ha.one, ?_⟩
  intro k hk
  rw [← ha.recurrence k hk]
  have hβ : 2 * (Real.cosh δ - 1) / (Real.cosh (δ*k) - Real.cosh δ) =
      (multiplier δ k)⁻¹ := by rw [multiplier, inv_div]
  rw [hβ, inv_mul_cancel_left₀ (multiplier_pos δ hδ hk).ne']

#check_certificate Pinning.DefinitionChecks.power_series
#check_certificate Pinning.DefinitionChecks.convolution_coefficients
#check_certificate Pinning.DefinitionChecks.coefficient_recurrence

end Pinning.DefinitionChecks
