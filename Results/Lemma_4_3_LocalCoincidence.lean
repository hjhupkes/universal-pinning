/-
Lemma 4.3. Local coincidence
Manuscript label: lem:local-coincidence

\begin{lemma}[Local coincidence]\label{lem:local-coincidence}
The set $U$ is open, $0\notin U$, and there is a unique holomorphic
map $\hol:U\to\C\setminus\{0\}$ such that $S=T\circ \hol$ on $U$.
It satisfies the equivariance relations
\begin{equation}\label{eq:overlap-scaling}
 \rho U=U,\qquad \hol(\rho s)=\rho^{-1}\hol(s),\qquad s\in U.
\end{equation}
Suppose that $(s_j,t_j)\to(s_*,t_*)$ in $\C^2$, the $s_j$ are distinct,
and $S(s_j)=T(t_j)$ for every $j$. Then $s_*\in U$ and $\hol(s_*)=t_*$.
In particular,
\begin{equation}\label{eq:overlap-escape}
 |\hol(s)|\longrightarrow\infty
 \qquad\text{as }s\in U\text{ tends to any }s_*\in\partial U.
\end{equation}
\end{lemma}
-/

import Pinning.PinningAudit
import Pinning.ReciprocalTransition

#check_certificate Pinning.curve_overlap_domain_open
#check_certificate Pinning.curve_overlap_excludes_zero
#check_certificate Pinning.curve_overlap_transition_nonzero
#check_certificate Pinning.curve_overlap_transition_graph
#check_certificate Pinning.curve_overlap_transition_analytic
#check_certificate Pinning.transition_unique
#check_certificate Pinning.curve_overlap_domain_scaling
#check_certificate Pinning.transition_scaling
#check_certificate Pinning.curve_germ_relation_closed
#check_certificate Pinning.transition_escape_of_closed_graph
