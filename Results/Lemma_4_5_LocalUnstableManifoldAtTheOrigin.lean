/-
Lemma 4.5. Local unstable manifold at the origin
Manuscript label: lem:local-unstable

\begin{lemma}[Local unstable manifold at the origin]\label{lem:local-unstable}
There exists $0<\varepsilon\leq1/8$ such that for each
$\alpha\in(-\varepsilon,\varepsilon)$ there is a unique sequence
$(v_i)_{i\leq0}$ in $[-1/8,1/8]$ solving
\eqref{eq:stationary} at balance for $i\leq-1$ with $v_0=\alpha$
and $v_i\to0$ as $i\to-\infty$. It is given by
\[
 v_{-i}=Q(\rho^i\psi(\alpha))\quad(i\geq0),\qquad
 (v_{-1},v_0)=T(\psi(\alpha)).
\]
\end{lemma}
-/

import Pinning.PinningAudit
import Pinning.BalancedCanonicalTailChart
import Pinning.BalancedEntireSeparatrices
import Pinning.BalancedTailIdentification

#check_certificate Pinning.local_tail_existence_uniqueness
#check_certificate Pinning.canonical_real_q_recurrence
#check_certificate Pinning.canonical_q_real_derivative_zero
#check_certificate Pinning.canonical_real_q_zero
#check_certificate Pinning.canonical_real_rho_bounds
