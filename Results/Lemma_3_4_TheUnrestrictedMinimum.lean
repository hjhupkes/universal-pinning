/-
Lemma 3.4. The unrestricted minimum
Manuscript label: lem:unrestricted-min

\begin{lemma}[The unrestricted minimum]\label{lem:unrestricted-min}
If $u^*\in\mathcal M_d$ satisfies $\mathcal E_d(u^*)=m$, then
$\mathcal E_d(u^*)\leq\mathcal E_d(v)$ for every $v\in\mathcal A_d$.
\end{lemma}
-/

import PinningAudit
import Junction.BalancedUnrestricted
import Junction.OrderedBalancedMinimizer
import PaperVariational
import PinningNoteVariational

#check_certificate PinningNote.normalized_minimum_unrestricted
#check_certificate Junction.ordered_balanced_real_action_minimum
#check_certificate Junction.ordered_balanced_minimum_unrestricted
#check_certificate PinningNote.action_complement
