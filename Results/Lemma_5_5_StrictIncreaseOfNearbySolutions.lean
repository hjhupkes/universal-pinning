/-
Lemma 5.5. Strict increase of nearby solutions
Manuscript label: lem:pin-increase

\begin{lemma}[Strict increase of nearby solutions]\label{lem:pin-increase}
Let $d>0$ and let $u^*:\Z\to\R$ be strictly increasing with limits
\eqref{eq:int:limits}. There is $\varrho>0$ such that if $w\in\ell^2$,
$\|w\|_2<\varrho$ and
$u=u^*+w$ solves \eqref{eq:stationary} for $1/4<a<3/4$, then $u$
is strictly increasing and takes values in $(0,1)$.
\end{lemma}
-/

import Pinning.PinningAudit
import Pinning.NearbyStationaryFront

#check_certificate Pinning.nearby_increasing_front
