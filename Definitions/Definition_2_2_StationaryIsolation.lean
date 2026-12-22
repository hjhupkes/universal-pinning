/-
Definition 2.2. Stationary isolation
Manuscript label: def:stationary-isolation

\begin{definition}[Stationary isolation]\label{def:stationary-isolation}
Fix $(a,d)\in\Omega$. A front $u$ solving
\eqref{eq:stationary} is \emph{isolated in $u+\ell^2$} if there is
$r>0$ such that every $w\in\ell^2$ with $\|w\|_2<r$ for which
$u+w$ solves \eqref{eq:stationary} at the same parameter pair $(a,d)$ satisfies $w=0$.
\end{definition}
-/

import Pinning.PinningAudit
import Pinning.IncreasingFrontPersistence

set_option autoImplicit false
namespace Pinning.DefinitionChecks

open Filter Pinning.Lattice

/-- Lean specializes the isolation condition to a = 1/2. The hypothesis that u
    is a stationary front is supplied separately. -/
theorem stationary_isolation (d : ℝ) (u : ℤ → ℝ) :
    StationaryIsolated d u ↔
      ∃ r : ℝ, 0 < r ∧ ∀ w : LatticeL2, ‖w‖ < r →
        (∀ i, lineResidual (1/2) d (fun j => u j + w j) i = 0) → w = 0 :=
  Iff.rfl

/-- The planar criterion proves the isolation condition at the same parameter pair (a,d). -/
theorem stationary_isolation_at_parameter {a d : ℝ} (hd : 0 < d)
    {u : ℤ → ℝ} (hu : ∀ i, lineResidual a d u i = 0) (j : ℤ)
    (S : Set (ℝ × ℝ)) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hcover : ∀ w : LatticeL2, ‖w‖ < ρ →
      (∀ i, lineResidual a d (fun k => u k + w k) i = 0) →
      (u j + w j, u (j+1) + w (j+1)) ∈ S)
    (hisol : ∀ p ∈ S, dist p (u j, u (j+1)) < r → p = (u j, u (j+1))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : LatticeL2, ‖w‖ < ε →
      (∀ i, lineResidual a d (fun k => u k + w k) i = 0) → w = 0 :=
  ⟨min ρ r, planar_isolation_gives_l2_stationary_isolation hd.ne' hu j S hρ hr hcover hisol⟩

#check_certificate Pinning.DefinitionChecks.stationary_isolation
#check_certificate Pinning.DefinitionChecks.stationary_isolation_at_parameter

end Pinning.DefinitionChecks
