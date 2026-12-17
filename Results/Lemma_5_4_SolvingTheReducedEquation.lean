/-
Lemma 5.4. Solving the reduced equation
Manuscript label: lem:pin-nearby

\begin{lemma}[Solving the reduced equation]\label{lem:pin-nearby}
In the setting of Lemma~\ref{lem:pin-reduction}, suppose that $u^*$
is isolated at $a=1/2$ in the sense of
Definition~\ref{def:stationary-isolation}. For every $\rho>0$ there
are $r,\eta>0$ such that for each $|\alpha|\leq\eta$ the function
$e(\cdot,\alpha)$ attains its minimum on $[-r,r]$ at an interior
point $s_\alpha$. In particular,
\[
 G(s_\alpha,\alpha)=0,\qquad \|w(s_\alpha,\alpha)\|_2<\rho.
\]
\end{lemma}
-/

import Pinning.PinningAudit
import Pinning.ScalarReducedAction
import Pinning.PaperReduction

#check_certificate Pinning.Lattice.scalar_relative_action_nonconstant_of_isolation
#check_certificate Pinning.reduced_minimum_in_ball
