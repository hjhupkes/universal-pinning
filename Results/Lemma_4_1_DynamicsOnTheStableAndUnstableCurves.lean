/-
Lemma 4.1. Dynamics on the stable and unstable curves
Manuscript label: lem:curve-dynamics

\begin{lemma}[Dynamics on the stable and unstable curves]\label{lem:curve-dynamics}
Suppose $S,T:\R\to\R^2$ are continuous and satisfy
\eqref{eq:pathway-dynamics}. Then for all $s,t\in\R$,
\[
 F^i S(s)\longrightarrow(1,1),\qquad
 F^{-i}T(t)\longrightarrow(0,0)\qquad\text{as }i\to\infty.
\]
Each intersection $p_0=S(s_0)=T(t_0)$ generates a solution of \eqref{eq:stationary} with $a=1/2$ and limits \eqref{eq:int:limits}.
Its consecutive pairs are given by
\begin{equation}\label{eq:intersection-orbit}
 p_i=(u_{i-1},u_i)=S(\rho^i s_0)=T(\rho^{-i}t_0),\qquad i\in\Z.
\end{equation}
\end{lemma}
-/

import Pinning.PinningAudit
import Pinning.PlanarStationaryIsolation
import Pinning.SpatialDynamics

#check_certificate Pinning.orbit_unique
#check_certificate Pinning.curve_iterates_limit
#check_certificate Pinning.curve_intersection_dynamics
#check_certificate Pinning.stationary_spatial_mesh_encoding
#check_certificate Pinning.Lattice.stationary_two_coordinate_unique
#check_certificate Pinning.balanced_characteristic_roots
#check_certificate Pinning.Series.mesh_characteristic_identity
