/-
Lemma 3.4. The unrestricted minimum
Manuscript label: lem:unrestricted-min

\begin{lemma}[The unrestricted minimum]\label{lem:unrestricted-min}
If $u^*\in\mathcal M_d$ satisfies $\mathcal E_d(u^*)=m$, then
$\mathcal E_d(u^*)\leq\mathcal E_d(v)$ for every $v\in\mathcal A_d$.
\end{lemma}
-/

import Pinning.PinningAudit
import Pinning.BalancedUnrestricted
import Pinning.OrderedBalancedMinimizer
import Pinning.PaperVariational
import Pinning.PinningNoteVariational

#check_certificate Pinning.normalized_minimum_unrestricted
#check_certificate Pinning.Lattice.ordered_balanced_real_action_minimum
#check_certificate Pinning.Lattice.ordered_balanced_minimum_unrestricted
#check_certificate Pinning.action_complement
