import Junction.IsolatedBalancedPersistence
import Junction.PlanarStationaryIsolation
import Junction.HomogeneousLowerEdge
import Junction.BalancedTwoTailCapture

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace PinningNote
open Junction

/-- The literal increasing-front convention of the working note. -/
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

theorem action_term_complement (d : ℝ) (w : ℤ → ℝ) (n : ℤ) :
    balancedActionTerm d (fun j => 1 - w j) n = balancedActionTerm d w n := by
  unfold balancedActionTerm balancedWell
  ring

theorem action_complement (d : ℝ) (w : ℤ → ℝ) :
    action d (fun j => 1 - w j) = action d w := by
  apply tsum_congr
  exact action_term_complement d w

theorem complement_front {a d : ℝ} {w : ℤ → ℝ}
    (hrange : ∀ n, 0 < w n ∧ w n < 1) (hm : StrictAnti w)
    (hs : ∀ n, lineResidual a d w n = 0)
    (hl : Tendsto w atBot (nhds 1)) (hr : Tendsto w atTop (nhds 0)) :
    IncreasingFront (1-a) d (fun n => 1-w n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    constructor <;> linarith [(hrange n).1, (hrange n).2]
  · intro i j hij
    have h := hm hij
    linarith
  · intro n
    rw [line_state_reflection, hs, neg_zero]
  · simpa only [sub_self] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℤ => (1:ℝ)) atBot (nhds 1)).sub hl)
  · simpa only [sub_zero] using (tendsto_const_nhds.sub hr)

/-- Complete core of the note's minimizing-front lemma in its natural orientation. -/
theorem exists_increasing_action_minimizer {d : ℝ} (hd : 0 < d) :
    ∃ w : ℤ → ℝ, IncreasingFront (1/2) d w ∧ IsActionMinimizer d w ∧
      ∀ x : LatticeL2, action d w ≤ action d (fun n => w n + x n) := by
  obtain ⟨s,hs,_hm,hstep,hstat,hsum,_hbound,hl,hr,hmin,hl2⟩ :=
    exists_balanced_full_action_minimum hd
  let w : ℤ → ℝ := fun n => 1-s n
  have hanti : StrictAnti s := strictAnti_int_of_succ_lt hstep
  have hfront : IncreasingFront (1/2) d w := by
    simpa only [show (1:ℝ)-1/2=1/2 by norm_num] using
      complement_front hs hanti hstat hl hr
  have hsumw : Summable (balancedActionTerm d w) := by
    convert hsum using 1
    funext n
    exact action_term_complement d s n
  have hminw : ∀ q : ℤ → ℝ, Tendsto q atBot (nhds 0) →
      Tendsto q atTop (nhds 1) → Summable (balancedActionTerm d q) →
        action d w ≤ action d q := by
    intro q hql hqr hqsum
    have hql' : Tendsto (fun n => 1-q n) atBot (nhds 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds.sub hql)
    have hqr' : Tendsto (fun n => 1-q n) atTop (nhds 0) := by
      simpa only [sub_self] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℤ => (1:ℝ)) atTop (nhds 1)).sub hqr)
    have hqsum' : Summable (balancedActionTerm d (fun n => 1-q n)) := by
      convert hqsum using 1
      funext n
      exact action_term_complement d q n
    have h := hmin (fun n => 1-q n) hql' hqr' hqsum'
    change action d s ≤ action d (fun n => 1-q n) at h
    rw [action_complement] at h
    simpa only [w, action_complement] using h
  refine ⟨w,hfront,⟨hsumw,hminw⟩,?_⟩
  intro x
  have h := (hl2 (fun n => -x n) (lp.memℓp (-x))).2
  have he : (fun n => s n + -x n) = (fun n => 1-(w n+x n)) := by
    funext n
    dsimp [w]
    ring
  change action d s ≤ action d (fun n => s n + -x n) at h
  rw [he,action_complement] at h
  simpa only [w,action_complement] using h

/-- The entire persistence conclusion, including closed parameter endpoints,
strict increase, the stationary recurrence, range and both natural end states. -/
theorem increasing_minimizer_persistence {d : ℝ} (hd : 0 < d) {w : ℤ → ℝ}
    (hw : IncreasingFront (1/2) d w)
    (hsum : Summable (balancedActionTerm d w))
    (hmin : ∀ x : LatticeL2, action d w ≤ action d (fun n => w n+x n))
    (hiso : StationaryIsolated d w) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧
      ∀ a ∈ Set.Icc (1/2-ε) (1/2+ε), ∃ q, IncreasingFront a d q := by
  let s : ℤ → ℝ := fun n => 1-w n
  have hs : ∀ n, 0 ≤ s n ∧ s n ≤ 1 := by
    intro n
    dsimp [s]
    constructor <;> linarith [(hw.1 n).1,(hw.1 n).2]
  have hsstat : ∀ n, lineResidual (1/2) d s n=0 := by
    intro n
    have h := line_state_reflection (1/2) d w n
    norm_num only [show (1:ℝ)-1/2=1/2 by norm_num,hw.2.2.1 n,neg_zero] at h
    exact h
  have hsstep : ∀ n, s (n+1)<s n := by
    intro n
    have h := hw.2.1 (show n<n+1 by omega)
    dsimp [s]
    linarith
  have hsl : Tendsto s atBot (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hw.2.2.2.1)
  have hsr : Tendsto s atTop (nhds 0) := by
    simpa only [sub_self] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℤ => (1:ℝ)) atTop (nhds 1)).sub hw.2.2.2.2)
  have hssum : Summable (balancedActionTerm d s) := by
    convert hsum using 1
    funext n
    exact action_term_complement d w n
  have hsmin : ∀ v : LatticeL2, action d s ≤ action d (fun n => s n+v n) := by
    intro v
    have h := hmin (-v)
    have he : (fun n => w n+(-v) n) = (fun n => 1-(s n+v n)) := by
      funext n
      change w n + -v n=1-(s n+v n)
      dsimp [s]
      ring
    rw [he, action_complement] at h
    simpa only [s,action_complement] using h
  have hsiso : ∃ r : ℝ, 0 < r ∧ ∀ v : LatticeL2, ‖v‖ < r →
      (∀ n, lineResidual (1/2) d (fun j => s j+v j) n=0) → v=0 := by
    obtain ⟨r,hr,hisol⟩ := hiso
    refine ⟨r,hr,fun v hv hstat => ?_⟩
    have hneg : -v=0 := hisol (-v) (by simpa using hv) (fun n => by
      have h := line_state_reflection (1/2) d (fun j => s j+v j) n
      norm_num only [show (1:ℝ)-1/2=1/2 by norm_num,hstat n,neg_zero] at h
      have he : (fun j => 1-(s j+v j)) = (fun j => w j+(-v) j) := by
        funext j
        change 1-(s j+v j)=w j + -v j
        dsimp [s]
        ring
      rw [he] at h
      exact h)
    exact neg_eq_zero.mp hneg
  obtain ⟨η,hη,hηsmall,hpersist⟩ := isolated_balanced_lattice_pinning hd hs hssum
    hsstep hsl hsr hsstat hsmin hsiso
  refine ⟨η/2, by positivity, by linarith, fun a ha => ?_⟩
  have hab : |(1-a)-1/2|<η := abs_lt.mpr ⟨by linarith [ha.1,ha.2],by linarith [ha.1,ha.2]⟩
  obtain ⟨v,hvstat,hvrange,hvmono,hvl,hvr⟩ := hpersist (1-a) hab
  have h := complement_front hvrange hvmono hvstat hvl hvr
  exact ⟨_,by simpa only [sub_sub_cancel] using h⟩

/-- Literal hypotheses of the note's persistence lemma: a global finite-action
minimum and stationary isolation. The affine minimum is derived here. -/
theorem persistence_from_note_hypotheses {d : ℝ} (hd : 0 < d) {w : ℤ → ℝ}
    (hw : IncreasingFront (1/2) d w) (hm : IsActionMinimizer d w)
    (hiso : StationaryIsolated d w) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧
      ∀ a ∈ Set.Icc (1/2-ε) (1/2+ε), ∃ q, IncreasingFront a d q := by
  have hl2 : ∀ x : LatticeL2, action d w ≤ action d (fun n => w n+x n) := by
    intro x
    have hs := balanced_l2_perturbation_summable hd.le
      (fun n => ⟨(hw.1 n).1.le,(hw.1 n).2.le⟩) hm.1 (lp.memℓp x)
    have hz := real_l2_sequence_tendsto_cofinite_zero (lp.memℓp x)
    exact hm.2 _ (by simpa using hw.2.2.2.1.add (hz.mono_left atBot_le_cofinite))
      (by simpa using hw.2.2.2.2.add (hz.mono_left atTop_le_cofinite)) hs
  exact increasing_minimizer_persistence hd hw hm.1 hl2 hiso

theorem exists_increasing_minimizer_operator_package {d : ℝ} (hd : 0 < d) :
    ∃ w : ℤ → ℝ, IncreasingFront (1/2) d w ∧ IsActionMinimizer d w ∧
      ∃ hs : ∀ n, 0 ≤ w n ∧ w n ≤ 1,
        IsSelfAdjoint (balancedHessianOperator d w hs) ∧
        (∀ x : LatticeL2, 0 ≤ inner ℝ x (balancedHessianOperator d w hs x)) ∧
        Module.rank ℝ (LinearMap.ker (balancedHessianOperator d w hs).toLinearMap) ≤ 1 ∧
        (balancedHessianOperator d w hs).IsFredholm ∧
        ∃ e : (balancedHessianOperator d w hs).kerᗮ ≃L[ℝ]
          (balancedHessianOperator d w hs).kerᗮ,
          ∀ x : (balancedHessianOperator d w hs).kerᗮ,
            (e x : LatticeL2) = balancedHessianOperator d w hs (x : LatticeL2) := by
  obtain ⟨w,hw,hm,hl2⟩ := exists_increasing_action_minimizer hd
  have hs : ∀ n, 0 ≤ w n ∧ w n ≤ 1 := fun n => ⟨(hw.1 n).1.le,(hw.1 n).2.le⟩
  have hmin : ∀ x : ℤ → ℝ, Memℓp x 2 →
      action d w ≤ action d (fun n => w n+x n) := fun x hx => hl2 ⟨x,hx⟩
  obtain ⟨hadj,hpos,hrank,_hsymm,_hcoeff⟩ :=
    balanced_minimizer_linearization hd hs hm.1 hmin
  obtain ⟨_hc,_hb,hfred,_hrange,hi⟩ := balanced_hessian_fredholm_package hd.le hs hm.1
  exact ⟨w,hw,hm,hs,hadj,fun x => (hpos x).2,hrank,hfred,hi⟩

/-- Exact checked final step of the geometric isolation argument. The covering
set and its isolated pair are hypotheses, not a purported proof of Ushiki. -/
theorem note_isolation_from_planar_input {d : ℝ} (hd : 0 < d) {w : ℤ → ℝ}
    (hw : ∀ n, lineResidual (1/2) d w n = 0) (j : ℤ)
    (S : Set (ℝ × ℝ)) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hcover : ∀ x : LatticeL2, ‖x‖ < ρ →
      (∀ n, lineResidual (1/2) d (fun i => w i+x i) n = 0) →
      (w j+x j,w (j+1)+x (j+1)) ∈ S)
    (hpair : ∀ p ∈ S, dist p (w j,w (j+1)) < r → p=(w j,w (j+1))) :
    StationaryIsolated d w := by
  exact ⟨min ρ r,planar_isolation_gives_l2_stationary_isolation hd.ne' hw j S hρ hr hcover hpair⟩

/-- Only isolation is imported: existence and minimization are constructed. -/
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

theorem homogeneous_pinning_from_note_isolation {d : ℝ} (hd : 0 < d)
    (hiso : ∀ w, IncreasingFront (1/2) d w → IsActionMinimizer d w →
      StationaryIsolated d w) :
    (∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧
      Set.Icc (1/2-ε) (1/2+ε) ⊆ pinningSet d) ∧
      sInf (pinningSet d) < 1/2 ∧ 1/2 < sSup (pinningSet d) := by
  obtain ⟨ε,hε,hu,hi⟩ := pinning_interval_of_minimizer_isolation hd hiso
  exact ⟨⟨ε,hε,hu,hi⟩,strict_pinning_edges_of_interval hε hi⟩

#print axioms exists_increasing_action_minimizer
#print axioms increasing_minimizer_persistence
#print axioms persistence_from_note_hypotheses
#print axioms exists_increasing_minimizer_operator_package
#print axioms note_isolation_from_planar_input
#print axioms pinning_interval_of_minimizer_isolation
#print axioms homogeneous_pinning_from_note_isolation
end PinningNote
