/-
Lemma 5.2. Trivial kernel
Manuscript label: lem:pin-trivial

\begin{lemma}[Trivial kernel]\label{lem:pin-trivial}
Suppose $\ker H=\{0\}$. Then for some $\eta>0$ there is an analytic
map $w:(-\eta,\eta)\to\ell^2$ with $w(0)=0$ and
$\mathcal A(w(\alpha),\alpha)=0$. Every solution near $(0,0)$ lies
on this branch.
\end{lemma}
-/

import PinningAudit
import Junction.AnalyticImplicitBranch
import Junction.NondegenerateLatticeBranch
import PaperBranch

#check_certificate Junction.analytic_implicit_branch
#check_certificate PinningNote.analytic_unique_branch
#check_certificate Junction.relative_gradient_zero_of_stationary
