/-
Lemma 3.1. Attainment of the normalized minimum
Manuscript label: lem:normalized-min

\begin{lemma}[Attainment of the normalized minimum]\label{lem:normalized-min}
Every minimizing sequence for $\mathcal E_d$ on $\mathcal M_d$ has a
subsequence converging pointwise to some $u^*\in\mathcal M_d$ with
$\mathcal E_d(u^*)=m$.
\end{lemma}
-/

import PinningAudit
import Junction.BalancedAction
import PaperVariational
import PinningNoteVariational

#check_certificate PinningNote.normalized_minimizing_subsequence
#check_certificate PinningNote.action_complement
#check_certificate Junction.finite_ordered_balanced_action_end_states
