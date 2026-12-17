/-
Lemma 4.4. Balanced no-coincidence
Manuscript label: thm:balanced-no-common

\begin{lemma}[Balanced no-coincidence]\label{thm:balanced-no-common}
For every $h>0$, there is no nonempty open set $V\subset\C$ and
holomorphic map $H_V:V\to\C$ such that
\[
 S(s)=T(H_V(s))\quad\text{for all }s\in V,
\]
where $S,T$ are defined in \eqref{eq:pathway-curves}.
\end{lemma}
-/

import Pinning.PinningAudit
import Pinning.BalancedSeparatrixNoncoincidence

#check_certificate Pinning.balanced_separatrices_no_common_germ
