import Pinning.IsolatedBalancedPersistence
import Pinning.PlanarStationaryIsolation

set_option autoImplicit false
noncomputable section
namespace Pinning

open Filter
open scoped Topology
open Pinning.Lattice

/-- A strictly increasing stationary front connecting zero to one. -/
def IncreasingFront (a d : ℝ) (w : ℤ → ℝ) : Prop :=
  (∀ n, 0 < w n ∧ w n < 1) ∧ StrictMono w ∧
    (∀ n, lineResidual a d w n = 0) ∧
    Tendsto w atBot (nhds 0) ∧ Tendsto w atTop (nhds 1)

def pinningSet (d : ℝ) : Set ℝ :=
  {a | 0 ≤ a ∧ a ≤ 1 ∧ ∃ w : ℤ → ℝ,
    (∀ n, 0 ≤ w n ∧ w n ≤ 1) ∧ Monotone w ∧
      (∀ n, lineResidual a d w n = 0) ∧
      Tendsto w atBot (nhds 0) ∧ Tendsto w atTop (nhds 1)}

def action (d : ℝ) (w : ℤ → ℝ) : ℝ := ∑' n, balancedActionTerm d w n

def IsActionMinimizer (d : ℝ) (w : ℤ → ℝ) : Prop :=
  Summable (balancedActionTerm d w) ∧
    ∀ q : ℤ → ℝ, Tendsto q atBot (nhds 0) → Tendsto q atTop (nhds 1) →
      Summable (balancedActionTerm d q) → action d w ≤ action d q

def StationaryIsolated (d : ℝ) (w : ℤ → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ x : LatticeL2, ‖x‖ < r →
    (∀ n, lineResidual (1/2) d (fun j => w j + x j) n = 0) → x = 0

/-- An increasing balanced front minimizing the action over all admissible profiles. -/
theorem exists_increasing_action_minimizer {d : ℝ} (hd : 0 < d) :
    ∃ w : ℤ → ℝ, IncreasingFront (1/2) d w ∧ IsActionMinimizer d w ∧
      ∀ x : LatticeL2, action d w ≤ action d (fun n => w n + x n) := by
  obtain ⟨s,hs,hm,hstat,hsum,_hbound,hl,hr,hmin,hl2⟩ :=
    exists_balanced_full_action_minimum hd
  exact ⟨s,⟨hs,hm,hstat,hl,hr⟩,⟨hsum,hmin⟩,fun x => (hl2 x (lp.memℓp x)).2⟩

/-- The entire persistence conclusion, including closed parameter endpoints,
strict increase, the stationary recurrence, range and both natural end states. -/
theorem increasing_minimizer_persistence {d : ℝ} (hd : 0 < d) {w : ℤ → ℝ}
    (hw : IncreasingFront (1/2) d w)
    (hsum : Summable (balancedActionTerm d w))
    (hmin : ∀ x : LatticeL2, action d w ≤ action d (fun n => w n+x n))
    (hiso : StationaryIsolated d w) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧
      ∀ a ∈ Set.Icc (1/2-ε) (1/2+ε), ∃ q, IncreasingFront a d q := by
  obtain ⟨η,hη,hηsmall,hpersist⟩ := isolated_balanced_lattice_pinning hd
    (fun n => ⟨(hw.1 n).1.le,(hw.1 n).2.le⟩) hsum
    (fun n => hw.2.1 (show n < n+1 by omega)) hw.2.2.2.1 hw.2.2.2.2 hw.2.2.1 hmin hiso
  refine ⟨η/2, by positivity, by linarith, fun a ha => ?_⟩
  have hab : |a-1/2| < η := abs_lt.mpr ⟨by linarith [ha.1],by linarith [ha.2]⟩
  obtain ⟨v,hvstat,hvrange,hvmono,hvl,hvr⟩ := hpersist a hab
  exact ⟨fun n => w n + v n,hvrange,hvmono,hvstat,hvl,hvr⟩

/-- Stationary isolation of a balanced action minimizer implies persistence near balance. -/
theorem persistence_of_isolated_minimum {d : ℝ} (hd : 0 < d) {w : ℤ → ℝ}
    (hw : IncreasingFront (1/2) d w) (hm : IsActionMinimizer d w)
    (hiso : StationaryIsolated d w) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧
      ∀ a ∈ Set.Icc (1/2-ε) (1/2+ε), ∃ q, IncreasingFront a d q := by
  have hl2 : ∀ x : LatticeL2, action d w ≤ action d (fun n => w n+x n) := by
    intro x
    exact (balanced_front_l2_action_minimum hd.le
      (fun n => ⟨(hw.1 n).1.le,(hw.1 n).2.le⟩) hm.1
      hw.2.2.2.1 hw.2.2.2.2 hm.2 x (lp.memℓp x)).2
  exact increasing_minimizer_persistence hd hw hm.1 hl2 hiso

/-- Isolation of one consecutive pair implies stationary isolation in ℓ². -/
theorem stationary_isolation_of_isolated_pair {d : ℝ} (hd : 0 < d) {w : ℤ → ℝ}
    (hw : ∀ n, lineResidual (1/2) d w n = 0) (j : ℤ)
    (S : Set (ℝ × ℝ)) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hcover : ∀ x : LatticeL2, ‖x‖ < ρ →
      (∀ n, lineResidual (1/2) d (fun i => w i+x i) n = 0) →
      (w j+x j,w (j+1)+x (j+1)) ∈ S)
    (hpair : ∀ p ∈ S, dist p (w j,w (j+1)) < r → p=(w j,w (j+1))) :
    StationaryIsolated d w := by
  exact ⟨min ρ r,planar_isolation_gives_l2_stationary_isolation hd.ne' hw j S hρ hr hcover hpair⟩

/-- An isolated balanced minimizer pins the lattice on an interval about balance. -/
theorem pinning_interval_of_minimizer_isolation {d : ℝ} (hd : 0 < d)
    (hiso : ∀ w, IncreasingFront (1/2) d w → IsActionMinimizer d w →
      StationaryIsolated d w) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧
      Set.Icc (1/2-ε) (1/2+ε) ⊆ pinningSet d := by
  obtain ⟨w,hw,hm,hl2⟩ := exists_increasing_action_minimizer hd
  obtain ⟨ε,hε,hεsmall,hp⟩ := increasing_minimizer_persistence hd hw hm.1 hl2 (hiso w hw hm)
  refine ⟨ε,hε,hεsmall,fun a ha => ?_⟩
  obtain ⟨q,hq⟩ := hp a ha
  exact ⟨by linarith [ha.1],by linarith [ha.2],q,
    fun n => ⟨(hq.1 n).1.le,(hq.1 n).2.le⟩,hq.2.1.monotone,hq.2.2⟩

theorem strict_pinning_edges_of_interval {d ε : ℝ} (hε : 0 < ε)
    (hi : Set.Icc (1/2-ε) (1/2+ε) ⊆ pinningSet d) :
    sInf (pinningSet d) < 1/2 ∧ 1/2 < sSup (pinningSet d) := by
  have hl := hi (show (1/2-ε : ℝ) ∈ Set.Icc (1/2-ε) (1/2+ε) by
    exact ⟨le_rfl,by linarith⟩)
  have hr := hi (show (1/2+ε : ℝ) ∈ Set.Icc (1/2-ε) (1/2+ε) by
    exact ⟨by linarith,le_rfl⟩)
  have hb : BddBelow (pinningSet d) := ⟨0,fun _ h => h.1⟩
  have hu : BddAbove (pinningSet d) := ⟨1,fun _ h => h.2.1⟩
  constructor
  · exact lt_of_le_of_lt (csInf_le hb hl) (by linarith)
  · exact lt_of_lt_of_le (by linarith) (le_csSup hu hr)

theorem positive_width_of_minimizer_isolation {d : ℝ} (hd : 0 < d)
    (hiso : ∀ w, IncreasingFront (1/2) d w → IsActionMinimizer d w →
      StationaryIsolated d w) :
    (∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧
      Set.Icc (1/2-ε) (1/2+ε) ⊆ pinningSet d) ∧
      sInf (pinningSet d) < 1/2 ∧ 1/2 < sSup (pinningSet d) := by
  obtain ⟨ε,hε,hu,hi⟩ := pinning_interval_of_minimizer_isolation hd hiso
  exact ⟨⟨ε,hε,hu,hi⟩,strict_pinning_edges_of_interval hε hi⟩

end Pinning
