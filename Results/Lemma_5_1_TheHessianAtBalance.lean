/-
Lemma 5.1. The Hessian at balance
Manuscript label: lem:pin-hessian

\begin{lemma}[The Hessian at balance]\label{lem:pin-hessian}
Let $d>0$ and let $u^*:\Z\to\R$ satisfy \eqref{eq:int:limits}. Then
the operator $H$ is bounded and self-adjoint on $\ell^2$.
Its kernel $K$ has dimension at most one, and
$H:K^\perp\to K^\perp$ has a bounded inverse.
If $u^*$ is a minimizing front, then $H$ is also nonnegative.
\end{lemma}
-/

import Pinning.PinningAudit
import Pinning.LatticeHilbertQuadratic
import Pinning.PaperHessian

#check_certificate Pinning.hessian_for_end_limits
#check_certificate Pinning.Lattice.balanced_hessian_nonnegative_of_minimum
