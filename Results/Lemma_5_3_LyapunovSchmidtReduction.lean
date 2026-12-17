/-
Lemma 5.3. Lyapunov--Schmidt reduction
Manuscript label: lem:pin-reduction

\begin{lemma}[Lyapunov--Schmidt reduction]\label{lem:pin-reduction}
Suppose $\dim K=1$. Near $(s,\alpha)=(0,0)$ there is an analytic
map $y(s,\alpha)\in K^\perp$ with $y(0,0)=\partial_s y(0,0)=0$
that solves \eqref{eq:pin-range}. Set
\[
 w(s,\alpha)=s\phi+y(s,\alpha),\qquad
 e(s,\alpha)=\mathcal E(w(s,\alpha),\alpha).
\]
Then
\begin{equation}\label{eq:pin-reduced}
 \mathcal A(w(s,\alpha),\alpha)=G(s,\alpha)\phi,\qquad
 G(s,\alpha)=\partial_s e(s,\alpha).
\end{equation}
The functions $e$ and $G$ are analytic, and at balance
\[
 e(s,0)\geq e(0,0),\qquad G(0,0)=\partial_s G(0,0)=0.
\]
All nearby solutions of $\mathcal A(w,\alpha)=0$ are obtained by
taking $w=w(s,\alpha)$ with $G(s,\alpha)=0$.
\end{lemma}
-/

import Pinning.PinningAudit
import Pinning.ProjectedLatticeReduction
import Pinning.ReducedActionLifting
import Pinning.RelativeActionMinimum
import Pinning.ScalarKernelReduction
import Pinning.ScalarReducedAction
import Pinning.PaperReduction

#check_certificate Pinning.Lattice.balanced_projected_analytic_reduction
#check_certificate Pinning.Lattice.balanced_scalar_analytic_reduction
#check_certificate Pinning.Lattice.scalar_relative_action_analytic
#check_certificate Pinning.Lattice.reduced_relative_action_derivative
#check_certificate Pinning.Lattice.balanced_relative_action_minimum
#check_certificate Pinning.reduced_derivatives_at_balance
