/-
Lemma 4.7. Accumulation implies local coincidence
Manuscript label: lem:accumulation

\begin{lemma}[Accumulation implies local coincidence]\label{lem:accumulation}
Let $u$ solve \eqref{eq:stationary} at $a=1/2$ with limits
\eqref{eq:int:limits}. Consider a sequence $(w^{(j)})_{j\in\N}$ in
$\ell^2\setminus\{0\}$ that has $\|w^{(j)}\|_2\to0$ as $j\to\infty$
and for which each $u^{(j)}=u+w^{(j)}$ also solves \eqref{eq:stationary} at $a=1/2$.
Then there is a nonempty open set $V\subset\C$ and a
holomorphic map $\hol_V:V\to\C$ such that
\[
 S(s)=T(\hol_V(s))\quad\text{for all }s\in V.
\]
\end{lemma}
-/

import Pinning.PinningAudit
import Pinning.AccumulatingIntersections

#check_certificate Pinning.accumulating_stationary_germ
