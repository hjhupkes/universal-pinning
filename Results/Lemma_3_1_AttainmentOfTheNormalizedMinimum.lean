/-
Lemma 3.1. Attainment of the minimum on $\mathcal{M}$
Manuscript label: lem:normalized-min

\begin{lemma}[Attainment of the minimum on $\mathcal{M}$]\label{lem:normalized-min}
Every minimizing sequence for $\energy$ on $\mathcal{M}$ has a
subsequence converging pointwise to some $u^*\in\mathcal{M}$ with
$\energy(u^*)=m$.
\end{lemma}
-/

import Pinning.PinningAudit
import Pinning.ConstrainedMinimum

#check_certificate Pinning.normalized_minimizing_subsequence
#check_certificate Pinning.Lattice.finite_ordered_balanced_action_end_states
