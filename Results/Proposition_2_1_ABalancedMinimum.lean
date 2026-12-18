/-
Proposition 2.1. A balanced minimum
Manuscript label: lem:minimizer

\begin{proposition}[A balanced minimum; see \S\ref{app:minimum}]\label{lem:minimizer}
For every $d>0$ there is a minimizing front $u^*$ which solves
\eqref{eq:stationary} at $a=1/2$, takes values in $(0,1)$, and is
strictly increasing.
\end{proposition}
-/

import Pinning.PinningAudit
import Pinning.IncreasingFrontPersistence

#check_certificate Pinning.exists_increasing_action_minimizer
