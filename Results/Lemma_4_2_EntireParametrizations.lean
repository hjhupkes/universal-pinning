/-
Lemma 4.2. Entire parametrizations
Manuscript label: lem:entire-curves

\begin{lemma}[Entire parametrizations]\label{lem:entire-curves}
The series $Q$ converges on $\C$ and defines an entire function that
is real on the real axis. It satisfies $Q(0)=0$, $Q'(0)=1$ and
\begin{equation}\label{eq:functional}
 Q(\rho^{-1}s)-2Q(s)+Q(\rho s)+h^2g(Q(s);1/2)=0.
\end{equation}
The maps $S,T:\C\to\C^2$ in \eqref{eq:pathway-curves} are entire
and satisfy \eqref{eq:pathway-dynamics} for all complex parameters.
They are injective, with $S'(s)\ne(0,0)$ and $T'(t)\ne(0,0)$ for
all $s,t\in\C$.
Neither curve contains the opposite fixed point, i.e.,
$(0,0)\notin S(\C)$ and $(1,1)\notin T(\C)$.
\end{lemma}
-/

import Pinning.PinningAudit
import Pinning.BalancedEntireSeparatrices

#check_certificate Pinning.canonical_q_entire
#check_certificate Pinning.canonical_q_zero
#check_certificate Pinning.canonical_q_deriv_zero
#check_certificate Pinning.canonical_q_real
#check_certificate Pinning.canonical_q_recurrence
#check_certificate Pinning.stable_one_equivariance
#check_certificate Pinning.unstable_zero_equivariance
#check_certificate Pinning.separatrix_endpoints
#check_certificate Pinning.stable_one_injective
#check_certificate Pinning.unstable_zero_injective
#check_certificate Pinning.stable_one_immersion
#check_certificate Pinning.unstable_zero_immersion
#check_certificate Pinning.separatrix_opposite_endpoints
