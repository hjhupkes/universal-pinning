/-
Lemma 4.6. Stationary fronts as intersections
Manuscript label: lem:tail-intersection

\begin{lemma}[Stationary fronts as intersections]\label{lem:tail-intersection}
Let $\varepsilon$ be as in Lemma~\ref{lem:local-unstable}.
Let $u$ solve \eqref{eq:stationary} at $a=1/2$ with limits
\eqref{eq:int:limits}, and let $L,R\in\Z$ be such that $L\leq R$ and
\[
 |u_{L-i}|<\varepsilon,\qquad |1-u_{R+i}|<\varepsilon,
 \qquad i\geq0.
\]
Then, with $M=R-L+1$,
\begin{equation}\label{eq:core-pair}
 (u_R,u_{R+1})=T\big(\rho^{-M}\psi(u_L)\big)
             =S\big(\psi(1-u_R)\big).
\end{equation}
\end{lemma}
-/

import Pinning.PinningAudit
import Pinning.AccumulatingIntersections

#check_certificate Pinning.arbitrary_tail_cutoffs
