/-
Theorem 1.1. Positive pinning width
Manuscript label: thm:H

\begin{theorem}[Positive pinning width; see \S\ref{sec:proof}]\label{thm:H}
For every $d>0$ there is $\epsilon\in(0,1/2)$ such that
\begin{equation}\label{eq:target}
 [1/2-\epsilon,1/2+\epsilon]\subseteq\mathcal P(d).
\end{equation}
In particular,
\begin{equation}\label{eq:edges}
 a^-(d)<\frac12<a^+(d).
\end{equation}
\end{theorem}
-/

import Pinning.PinningAudit
import Pinning.BalancedPinning

#check_certificate Pinning.homogeneous_pinning_all_diffusions
