/-
Proposition 2.4. Persistence of an isolated minimum
Manuscript label: lem:persistence

\begin{proposition}[Persistence of an isolated minimum; see \S\ref{app:persistence}]\label{lem:persistence}
Let $d>0$ and let $u^*$ be a strictly increasing minimizing front solving
\eqref{eq:stationary} at $a=1/2$. Suppose $u^*$ is isolated in
$u^*+\ell^2(\Z)$ in the sense of Definition~\ref{def:stationary-isolation}.
There is $\epsilon>0$ such that \eqref{eq:stationary} has a strictly
increasing solution with values in $(0,1)$ and limits zero and one
for every $|a-1/2|\leq\epsilon$.
\end{proposition}
-/

import Pinning.PinningAudit
import Pinning.IncreasingFrontPersistence

#check_certificate Pinning.persistence_of_isolated_minimum
