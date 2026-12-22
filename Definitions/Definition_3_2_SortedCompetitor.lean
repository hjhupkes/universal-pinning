/-
Definition 3.2. Sorted competitor
Manuscript label: def:sorted-competitor

\begin{definition}[Sorted competitor]\label{def:sorted-competitor}
Let $v:\Z\to[0,1]$ and $N\in\N$. To form $\widehat v^{(N)}$, arrange the sequence
\begin{equation}\label{eq:unsorted-list}
 0,\ v_{-N},\ldots,v_N,\ 1
\end{equation}
in non-decreasing order, keeping all repetitions. Place the sorted
entries at consecutive lattice sites so that the first entry greater than or equal to
$1/2$ lies at site $1$. Extend the sequence by zero to the left and
by one to the right.
\end{definition}
-/

import Pinning.PinningAudit
import Pinning.ConstrainedMinimum

set_option autoImplicit false
namespace Pinning.DefinitionChecks

open Filter Pinning.Lattice

/-- Lean sorts the interior list with repetitions. The extension supplies the
    endpoints 0 and 1, and the translate puts the first value ≥ 1/2 at site 1. -/
theorem sorted_competitor (v : ℤ → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (N : ℕ) :
    let xs := (List.range (2*N+1)).map (fun i => v (-(N:ℤ) + i))
    ∃ (ys : List ℝ) (j : ℤ), ys.Perm xs ∧ ys.Pairwise (· ≤ ·) ∧
      let vHat := fun i => finiteBalancedProfile ys (i+j)
      OrderedBalancedCrossing vHat ∧ (∀ i, 1/2 ≤ vHat i ↔ 1 ≤ i) ∧
      Tendsto vHat atBot (nhds 0) ∧ Tendsto vHat atTop (nhds 1) := by
  intro xs
  have hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1 := by
    intro x h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact hv _
  obtain ⟨ys, j, hp, ho, _, _, h⟩ := sorted_competitor_placement xs hx
  exact ⟨ys, j, hp, ho, h⟩

/-- Extend the sequence by zero to the left and by one to the right. -/
theorem sorted_extension (ys : List ℝ) (i : ℤ) :
    finiteBalancedProfile ys i = if i < 0 then 0 else ys.getD i.toNat 1 :=
  rfl

#check_certificate Pinning.DefinitionChecks.sorted_competitor
#check_certificate Pinning.DefinitionChecks.sorted_extension

end Pinning.DefinitionChecks
