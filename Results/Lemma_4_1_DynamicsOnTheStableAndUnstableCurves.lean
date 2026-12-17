/-
Lemma 4.1. Dynamics on the stable and unstable curves
Manuscript label: lem:curve-dynamics

\begin{lemma}[Dynamics on the stable and unstable curves]\label{lem:curve-dynamics}
Suppose $S,T:\R\to\R^2$ are continuous and satisfy
\eqref{eq:pathway-dynamics}. Then for all $s,t\in\R$,
\[
 F^i S(s)\longrightarrow(1,1),\qquad
 F^{-i}T(t)\longrightarrow(0,0)\qquad(i\to\infty).
\]
Each intersection $p_0=S(s_0)=T(t_0)$ determines a unique solution
of \eqref{eq:stationary} at balance with limits \eqref{eq:int:limits}.
Its consecutive pairs are given by
\begin{equation}\label{eq:intersection-orbit}
 p_i=(u_{i-1},u_i)=S(\rho^i s_0)=T(\rho^{-i}t_0),\qquad i\in\Z.
\end{equation}
\end{lemma}
-/

import PinningAudit
import ContRegimeI.Section2Parameters
import Junction.PlanarStationaryIsolation
import PaperDynamics
import PinningNoteSpatial

#check_certificate PinningNote.orbit_unique
#check_certificate PinningNote.curve_iterates_limit
#check_certificate PinningNote.curve_intersection_dynamics
#check_certificate PinningNote.stationary_spatial_note_encoding
#check_certificate Junction.stationary_two_coordinate_unique
#check_certificate PinningNote.balanced_characteristic_roots
#check_certificate ContRegimeI.Section2.paper_step
