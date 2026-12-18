/-
Lemma 4.7. Accumulation implies local coincidence
Manuscript label: lem:accumulation

\begin{lemma}[Accumulation implies local coincidence]\label{lem:accumulation}
Let $u$ solve \eqref{eq:stationary} at $a=1/2$ with limits zero and
one. Suppose $w^{(j)}\in\ell^2(\Z)\setminus\{0\}$ satisfy
$\|w^{(j)}\|_2\to0$ and each $u^{(j)}=u+w^{(j)}$ solves the same
equation. Then there is a nonempty open set $V\subset\C$ and a
holomorphic map $H_V:V\to\C$ such that
\[
 S(s)=T(H_V(s))\quad\text{for all }s\in V.
\]
\end{lemma}
-/

import Pinning.PinningAudit
import Pinning.AccumulatingIntersections

#check_certificate Pinning.accumulating_stationary_germ
