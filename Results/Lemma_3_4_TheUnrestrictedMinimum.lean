/-
Lemma 3.4. The unrestricted minimum
Manuscript label: lem:unrestricted-min

\begin{lemma}[The unrestricted minimum]\label{lem:unrestricted-min}
If $u^*\in\mathcal{M}$ satisfies $\energy(u^*)=m$, then
$\energy(u^*)\leq\energy(v)$ for every $v\in\mathcal{A}$.
\end{lemma}
-/

import Pinning.PinningAudit
import Pinning.ConstrainedMinimum

#check_certificate Pinning.normalized_minimum_unrestricted
#check_certificate Pinning.Lattice.ordered_balanced_real_action_minimum
#check_certificate Pinning.Lattice.ordered_balanced_minimum_unrestricted
