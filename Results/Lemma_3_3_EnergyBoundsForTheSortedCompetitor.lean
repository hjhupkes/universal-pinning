/-
Lemma 3.3. Energy bounds for the sorted competitor
Manuscript label: lem:sorted-energy

\begin{lemma}[Energy bounds for the sorted competitor]\label{lem:sorted-energy}
For $v$ and $u^{(N)}$ as in Definition~\ref{def:sorted-competitor},
we have $u^{(N)}\in\mathcal M_d$ together with
\begin{align*}
 \sum_{i\in\Z}V(u_i^{(N)})=\sum_{i=-N}^{N}V(v_i),\text{ and}\quad
 \sum_{i\in\Z}(u_{i+1}^{(N)}-u_i^{(N)})^2
 \leq v_{-N}^2+\sum_{i=-N}^{N-1}(v_{i+1}-v_i)^2+(1-v_N)^2.
\end{align*}
In particular, if $v\in\mathcal A_d$, then
\begin{equation}\label{eq:sorted-energy}
 \mathcal E_d(u^{(N)})\leq
 \mathcal E_d(v)+\frac d2\big[v_{-N}^2+(1-v_N)^2\big].
\end{equation}
\end{lemma}
-/

import Pinning.PinningAudit
import Pinning.BalancedFinitePath
import Pinning.BalancedUnrestricted
import Pinning.OrderedBalancedMinimizer
import Pinning.PaperVariational

#check_certificate Pinning.sorted_segment
#check_certificate Pinning.Lattice.finite_balanced_segment_bound
#check_certificate Pinning.Lattice.finite_balanced_profile_action
#check_certificate Pinning.Lattice.finite_balanced_profile_range
#check_certificate Pinning.Lattice.finite_balanced_profile_antitone
#check_certificate Pinning.Lattice.finite_balanced_profile_end_states
#check_certificate Pinning.Lattice.balanced_connection_crossing
#check_certificate Pinning.Lattice.balanced_action_integer_translate
