/-
Lemma 3.1. Attainment of the minimum on M_d
Manuscript label: lem:normalized-min

\begin{lemma}[Attainment of the minimum on $\mathcal M_d$]\label{lem:normalized-min}
Every minimizing sequence for $\mathcal E_d$ on $\mathcal M_d$ has a
subsequence converging pointwise to some $u^*\in\mathcal M_d$ with
$\mathcal E_d(u^*)=m$.
\end{lemma}
-/

import Pinning.PinningAudit
import Pinning.ConstrainedMinimum

#check_certificate Pinning.normalized_minimizing_subsequence
#check_certificate Pinning.Lattice.finite_ordered_balanced_action_end_states
