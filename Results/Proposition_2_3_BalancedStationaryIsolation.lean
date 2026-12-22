/-
Proposition 2.3. Balanced stationary isolation
Manuscript label: prop:balanced-isolation

\begin{proposition}[Balanced stationary isolation; see \S\ref{app:isolation}]\label{prop:balanced-isolation}
Let $d>0$, and let $u:\Z\to(0,1)$ be a strictly increasing solution
of \eqref{eq:stationary} at $a=1/2$ with limits \eqref{eq:int:limits}.
Then $u$ is isolated in $u+\ell^2$.
\end{proposition}
-/

import Pinning.PinningAudit
import Pinning.BalancedPinning

#check_certificate Pinning.balanced_front_stationary_isolated
