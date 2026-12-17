import Pinning.ThresholdMargins
import Pinning.StationaryStrict

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- The current manuscript's stationary connections, with no monotonicity
    or outgoing symmetry hypothesis. -/
def IsStationaryConnection (a d : ℝ) (W : Vertex → ℝ) : Prop :=
  (∀ x, residual a d W x=0) ∧ IsConnectionBarrier a d W

def HasStationaryConnection (a d : ℝ) : Prop :=
  ∃ W, IsStationaryConnection a d W

theorem incoming_cap_below_connection {a d H : ℝ} {W : Vertex → ℝ}
    (hW : IsConnectionBarrier a d W) (hH : H < 1) :
    ∃ N : ℕ, ∀ x, incomingCap H N x ≤ W x := by
  obtain ⟨N,hN⟩ := incoming_limit_one_exceeds_cap hH hW.2.2.1
  refine ⟨N,fun x => ?_⟩
  cases x with
  | junction => simpa [incomingCap,incomingStep] using (hW.2.1 .junction).1
  | site j n =>
    cases j with
    | incoming =>
      by_cases hn : N ≤ n
      · simpa [incomingCap,incomingStep,hn] using hN n hn
      · simpa [incomingCap,incomingStep,hn] using (hW.2.1 (.site .incoming n)).1
    | out₁ => simpa [incomingCap,incomingStep] using (hW.2.1 (.site .out₁ n)).1
    | out₂ => simpa [incomingCap,incomingStep] using (hW.2.1 (.site .out₂ n)).1

theorem connection_below_merging_cap {a d H : ℝ} {W : Vertex → ℝ}
    (hW : IsConnectionBarrier a d W) (hH : H < 1) :
    ∃ N : ℕ, ∀ x, W x ≤ mergingCap H N N x := by
  obtain ⟨N,hN⟩ := merging_limits_zero_exceed_reflected_cap hH hW.2.2.2.1 hW.2.2.2.2
  refine ⟨N,fun x => ?_⟩
  cases x with
  | junction => simpa [mergingCap,leftPreparation] using (hW.2.1 .junction).2
  | site j n =>
    cases j with
    | incoming => simpa [mergingCap,leftPreparation] using (hW.2.1 (.site .incoming n)).2
    | out₁ =>
      by_cases hn : N ≤ n
      · simp only [mergingCap,leftPreparation,ite_eq_left hn,sub_zero,mul_one]
        linarith [(hN n hn).1]
      · simpa [mergingCap,leftPreparation,hn] using (hW.2.1 (.site .out₁ n)).2
    | out₂ =>
      by_cases hn : N ≤ n
      · simp only [mergingCap,leftPreparation,ite_eq_left hn,sub_zero,mul_one]
        linarith [(hN n hn).2]
      · simpa [mergingCap,leftPreparation,hn] using (hW.2.1 (.site .out₂ n)).2

theorem stationary_connection_excludes_right_region {a d : ℝ} {W : Vertex → ℝ}
    (hd : 0 < d) (hW : IsStationaryConnection a d W) :
    ¬ RightTransmissionRegion a d := by
  intro hR
  obtain ⟨ha,ha1,_,H,_,hH1,hCap⟩ := hR
  obtain ⟨N,hN⟩ := incoming_cap_below_connection hW.2 hH1
  obtain ⟨u,hu,hl⟩ := hCap N
  have hi : ∀ x, u 0 x ≤ W x := by simpa only [hu.1] using hN
  have hb := solution_below_supersolution ha.le ha1.le hd.le hu.2.1 hu.2.2.2
    hu.2.2.1 hW.2.2.1 hW.2.1 hi
  have hle : 1 ≤ W .junction := le_of_tendsto (hl .junction)
    ((Filter.eventually_ge_atTop (0:ℝ)).mono fun t ht => hb .junction t ht)
  have hstrict := (stationary_connection_strict hd hW.1 hW.2 .junction).2
  exact (not_lt_of_ge hle) hstrict

theorem stationary_connection_excludes_left_region {a d : ℝ} {W : Vertex → ℝ}
    (hd : 0 < d) (hW : IsStationaryConnection a d W) :
    ¬ LeftTransmissionRegion a d := by
  intro hR
  obtain ⟨ha,ha1,_,H,_,hH1,hCap⟩ := hR
  obtain ⟨N,hN⟩ := connection_below_merging_cap hW.2 hH1
  obtain ⟨u,hu,hl⟩ := hCap N N
  have hi : ∀ x, W x ≤ u 0 x := by simpa only [hu.1] using hN
  have hb := solution_above_subsolution ha.le ha1.le hd.le hu.2.1 hu.2.2.2
    hu.2.2.1 hW.2.2.1 (fun x => (hW.1 x).ge) hi
  have hle : W .junction ≤ 0 := ge_of_tendsto (hl .junction)
    ((Filter.eventually_ge_atTop (0:ℝ)).mono fun t ht => hb .junction t ht)
  have hstrict := (stationary_connection_strict hd hW.1 hW.2 .junction).1
  exact (not_lt_of_ge hle) hstrict

/-- Entire updated stationary-obstruction proposition, including necessity
    of both threshold inequalities, without assuming a classification. -/
theorem stationary_connection_threshold_localization {a d : ℝ} {W : Vertex → ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hd : 0 < d) (hW : IsStationaryConnection a d W) :
    (¬ RightTransmissionRegion a d) ∧ (¬ LeftTransmissionRegion a d) ∧
      incomingThreshold d ≤ a ∧ a ≤ mergingThreshold d := by
  have hr := stationary_connection_excludes_right_region hd hW
  have hl := stationary_connection_excludes_left_region hd hW
  refine ⟨hr,hl,?_,?_⟩
  · by_contra h
    exact hr (below_incoming_threshold_in_right_region ha hd (lt_of_not_ge h))
  · by_contra h
    exact hl (above_merging_threshold_in_left_region ha1 hd (lt_of_not_ge h))

end
end Pinning.Lattice
