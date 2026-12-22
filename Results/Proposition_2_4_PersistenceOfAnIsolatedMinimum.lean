/-
Proposition 2.4. Persistence of an isolated minimum
Manuscript label: lem:persistence

\begin{proposition}[Persistence of an isolated minimum; see \S\ref{sec:persistence}]\label{lem:persistence}
Let $d>0$, let $u^*$ be a strictly increasing minimizing front solving
\eqref{eq:stationary} at $a=1/2$, and suppose $u^*$ is isolated in
$u^*+\ell^2$.
Then there is $\epsilon>0$ such that \eqref{eq:stationary} has a strictly
increasing solution with values in $(0,1)$ and limits \eqref{eq:int:limits}
for every $a$ with $|a-1/2|\leq\epsilon$.
\end{proposition}
-/

import Pinning.PinningAudit
import Pinning.IncreasingFrontPersistence

#check_certificate Pinning.persistence_of_isolated_minimum
