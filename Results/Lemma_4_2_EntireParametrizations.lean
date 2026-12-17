/-
Lemma 4.2. Entire parametrizations
Manuscript label: prop:entire-curves

\begin{lemma}[Entire parametrizations]\label{prop:entire-curves}
The series $Q$ converges on $\C$ and defines an entire function, real
on the real axis, with $Q(0)=0$, $Q'(0)=1$, and
\begin{equation}\label{eq:functional}
 Q(s/\rho)=2Q(s)-Q(\rho s)-h^2g(Q(s);1/2).
\end{equation}
The maps $S,T:\C\to\C^2$ in \eqref{eq:pathway-curves} are entire
and satisfy \eqref{eq:pathway-dynamics} for all complex parameters.
They are injective, with $S'(s)\ne(0,0)$ and $T'(t)\ne(0,0)$ for
all $s,t\in\C$.
Neither curve contains the opposite fixed point, i.e.,
$(0,0)\notin S(\C)$ and $(1,1)\notin T(\C)$.
\end{lemma}
-/

import PinningAudit
import BalancedEntireSeparatrices

#check_certificate PinningNote.canonical_q_entire
#check_certificate PinningNote.canonical_q_zero
#check_certificate PinningNote.canonical_q_deriv_zero
#check_certificate PinningNote.canonical_q_real
#check_certificate PinningNote.canonical_q_recurrence
#check_certificate PinningNote.stable_one_equivariance
#check_certificate PinningNote.unstable_zero_equivariance
#check_certificate PinningNote.separatrix_endpoints
#check_certificate PinningNote.stable_one_injective
#check_certificate PinningNote.unstable_zero_injective
#check_certificate PinningNote.stable_one_immersion
#check_certificate PinningNote.unstable_zero_immersion
#check_certificate PinningNote.separatrix_opposite_endpoints
