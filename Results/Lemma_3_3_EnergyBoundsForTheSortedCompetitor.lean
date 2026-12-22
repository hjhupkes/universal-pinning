/-
Lemma 3.3. Energy bounds for the sorted competitor
Manuscript label: lem:sorted-energy

\begin{lemma}[Energy bounds for the sorted competitor]\label{lem:sorted-energy}
For $v$ and $\widehat v^{(N)}$ as in Definition~\ref{def:sorted-competitor},
we have $\widehat v^{(N)}\in\mathcal{M}$ together with the potential identity
\begin{equation}\label{eq:sorted-bounds:potential}
\begin{aligned}
 \sum_{i\in\Z}V(\widehat v_i^{(N)})&=\sum_{i=-N}^{N}V(v_i)
 \end{aligned}
\end{equation}
and the kinetic inequality
\begin{equation}\label{eq:sorted-bounds:kinetic}
\begin{aligned}
 \sum_{i\in\Z}(\widehat v_{i+1}^{(N)}-\widehat v_i^{(N)})^2
 &\leq v_{-N}^2+\sum_{i=-N}^{N-1}(v_{i+1}-v_i)^2+(1-v_N)^2.
\end{aligned}
\end{equation}
In particular, if $v\in\mathcal{A}$, then
\begin{equation}\label{eq:sorted-energy}
 \energy(\widehat v^{(N)})\leq
 \energy(v)+\frac d2\big[v_{-N}^2+(1-v_N)^2\big].
\end{equation}
\end{lemma}
-/

import Pinning.PinningAudit
import Pinning.ConstrainedMinimum

#check_certificate Pinning.sorted_segment
#check_certificate Pinning.sorted_competitor_placement
#check_certificate Pinning.Lattice.finite_balanced_segment_bound
#check_certificate Pinning.Lattice.finite_balanced_profile_action
#check_certificate Pinning.Lattice.finite_balanced_profile_range
#check_certificate Pinning.Lattice.finite_balanced_profile_monotone
#check_certificate Pinning.Lattice.finite_balanced_profile_end_states
#check_certificate Pinning.Lattice.balanced_connection_crossing
#check_certificate Pinning.Lattice.balanced_action_integer_translate
