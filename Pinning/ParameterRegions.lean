import Pinning.WaveCriteria
import Pinning.LiftedWaveBlocking
import Pinning.SharpHalflineTable
import Pinning.MergingTable

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def incomingCap (H : ℝ) (N : ℕ) (x : Vertex) : ℝ := H*incomingStep N x
def mergingCap (H : ℝ) (N1 N2 : ℕ) (x : Vertex) : ℝ :=
  1-H*(1-leftPreparation N1 N2 x)

def HighOrbit (a d : ℝ) (Q : Vertex → ℝ) : Prop :=
  ∃ u, IsGlobalJunctionOrbit a d Q u ∧
    ∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1)
def LowOrbit (a d : ℝ) (Q : Vertex → ℝ) : Prop :=
  ∃ u, IsGlobalJunctionOrbit a d Q u ∧
    ∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 0)

def RightTransmissionRegion (a d : ℝ) : Prop :=
  0 < a ∧ a < 1 ∧ 0 < d ∧ ∃ H : ℝ, a < H ∧ H < 1 ∧
    ∀ N : ℕ, HighOrbit a d (incomingCap H N)
def LeftTransmissionRegion (a d : ℝ) : Prop :=
  0 < a ∧ a < 1 ∧ 0 < d ∧ ∃ H : ℝ, 1-a < H ∧ H < 1 ∧
    ∀ N1 N2 : ℕ, LowOrbit a d (mergingCap H N1 N2)
def RightBarrierRegion (a d : ℝ) : Prop :=
  0 < a ∧ a < 1 ∧ 0 < d ∧ ∃ c : ℝ, 0 < c ∧ c < a ∧
    ∃ U : Vertex → ℝ, IsConnectionBarrier c d U

theorem incomingCap_bounds {H : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ 1) (N : ℕ) :
    (∀ x, 0 ≤ incomingCap H N x ∧ incomingCap H N x ≤ H) ∧
      (∀ x, incomingCap H N x ≤ incomingStep N x) := by
  have hs (x : Vertex) : incomingStep N x=0 ∨ incomingStep N x=1 := by
    cases x with
    | junction => exact Or.inl rfl
    | site j n => cases j <;> simp [incomingStep] <;> omega
  constructor
  · intro x; rcases hs x with h | h <;> simp [incomingCap,h,hH0]
  · intro x; rcases hs x with h | h <;> simp [incomingCap,h,hH1]

theorem mergingCap_bounds {H : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ 1) (N1 N2 : ℕ) :
    ∀ x, 0 ≤ mergingCap H N1 N2 x ∧ mergingCap H N1 N2 x ≤ 1 := by
  have hs (x : Vertex) : leftPreparation N1 N2 x=0 ∨ leftPreparation N1 N2 x=1 := by
    cases x with
    | junction => exact Or.inr rfl
    | site j n => cases j <;> simp [leftPreparation] <;> omega
  intro x; rcases hs x with h | h <;> simp [mergingCap,h] <;> constructor <;> linarith

theorem right_region_high_tail {a d : ℝ} (h : RightTransmissionRegion a d) :
    ∃ H : ℝ, a < H ∧ H < 1 ∧ HighTailInvasion a d H := by
  obtain ⟨ha,ha1,hd,H,haH,hH1,hCap⟩ := h
  have hH0 : 0 ≤ H := (ha.trans haH).le
  refine ⟨H,haH,hH1,?_⟩
  intro Q hQ ht
  obtain ⟨N,hN⟩ := ht
  have hp := incomingCap_bounds hH0 hH1.le N
  exact ordered_data_high_invasion ⟨ha.le,ha1.le⟩ hd.le hQ (hCap N)
    (capped_profile_below_incoming_data (fun x => (hQ x).1) hp.2
      (fun x => (hp.1 x).2) hN)

theorem left_region_low_tail {a d : ℝ} (h : LeftTransmissionRegion a d) :
    ∃ H : ℝ, 1-a < H ∧ H < 1 ∧ ∀ Q : Vertex → ℝ,
      (∀ x, 0 ≤ Q x ∧ Q x ≤ 1) →
      (∃ N : ℕ, ∀ n ≥ N, H ≤ 1-Q (.site .out₁ n) ∧ H ≤ 1-Q (.site .out₂ n)) →
      LowOrbit a d Q := by
  obtain ⟨ha,ha1,hd,H,haH,hH1,hCap⟩ := h
  refine ⟨H,haH,hH1,?_⟩
  intro Q hQ ht
  obtain ⟨N,hN⟩ := ht
  apply ordered_data_low_invasion ⟨ha.le,ha1.le⟩ hd.le hQ (hCap N N)
  intro x
  cases x with
  | junction => simpa [mergingCap,leftPreparation] using (hQ .junction).2
  | site j n =>
    cases j with
    | incoming => simpa [mergingCap,leftPreparation] using (hQ (.site .incoming n)).2
    | out₁ =>
      by_cases hn : N ≤ n
      · simp only [mergingCap,leftPreparation,ite_eq_left hn,sub_zero,mul_one]
        linarith [(hN n hn).1]
      · simpa [mergingCap,leftPreparation,hn] using (hQ (.site .out₁ n)).2
    | out₂ =>
      by_cases hn : N ≤ n
      · simp only [mergingCap,leftPreparation,ite_eq_left hn,sub_zero,mul_one]
        linarith [(hN n hn).2]
      · simpa [mergingCap,leftPreparation,hn] using (hQ (.site .out₂ n)).2

theorem high_tail_criterion_in_right_region {a d H : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hd : 0 < d) (haH : a < H) (hH1 : H < 1)
    (h : HighTailInvasion a d H) : RightTransmissionRegion a d := by
  refine ⟨ha,ha1,hd,H,haH,hH1,?_⟩
  intro N
  have hc := (incomingCap_bounds (ha.trans haH).le hH1.le N).1
  exact h _ (fun x => ⟨(hc x).1,(hc x).2.trans hH1.le⟩)
    ⟨N,fun n hn => by simp [incomingCap,incomingStep,hn]⟩

theorem low_tail_criterion_in_left_region {a d H : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hd : 0 < d) (haH : 1-a < H) (hH1 : H < 1)
    (h : ∀ Q : Vertex → ℝ, (∀ x, 0 ≤ Q x ∧ Q x ≤ 1) →
      (∃ N : ℕ, ∀ n ≥ N, H ≤ 1-Q (.site .out₁ n) ∧ H ≤ 1-Q (.site .out₂ n)) →
      LowOrbit a d Q) : LeftTransmissionRegion a d := by
  refine ⟨ha,ha1,hd,H,haH,hH1,fun N1 N2 => ?_⟩
  apply h _ (mergingCap_bounds (show 0 ≤ H by linarith) hH1.le N1 N2)
  refine ⟨max N1 N2,fun n hn => ?_⟩
  have h1 : N1 ≤ n := (le_max_left _ _).trans hn
  have h2 : N2 ≤ n := (le_max_right _ _).trans hn
  simp [mergingCap,leftPreparation,h1,h2]

theorem right_region_threshold_bound {a d : ℝ} (h : RightTransmissionRegion a d) :
    a ≤ incomingThreshold d := by
  obtain ⟨H,haH,hH1,hTail⟩ := right_region_high_tail h
  apply incomingThreshold_ge_invading h.1 h.2.1
  intro N
  have hstep : ∀ x, 0 ≤ incomingStep N x ∧ incomingStep N x ≤ 1 := by
    have hc := (incomingCap_bounds (H:=1) (by norm_num) (by norm_num) N).1
    simpa [incomingCap] using hc
  obtain ⟨u,hu,hl⟩ := hTail _ hstep ⟨N,fun n hn => by simp [incomingStep,hn]; exact hH1.le⟩
  exact ⟨u,hu.1,hu.2.1,hu.2.2.1,hu.2.2.2,hl⟩

theorem left_region_threshold_bound {a d : ℝ} (h : LeftTransmissionRegion a d) :
    mergingThreshold d ≤ a := by
  obtain ⟨H,haH,hH1,hTail⟩ := left_region_low_tail h
  apply mergingThreshold_le_invading h.1 h.2.1
  intro N1 N2
  have hr : ∀ x, 0 ≤ leftPreparation N1 N2 x ∧ leftPreparation N1 N2 x ≤ 1 := by
    simpa [mergingCap] using mergingCap_bounds (H:=1) (by norm_num) (by norm_num) N1 N2
  obtain ⟨u,hu,hl⟩ := hTail _ hr ⟨max N1 N2,fun n hn => by
    have h1 := (le_max_left N1 N2).trans hn
    have h2 := (le_max_right N1 N2).trans hn
    constructor <;> simpa [leftPreparation,h1,h2] using hH1.le⟩
  exact ⟨u,hu.1,hu.2.1,hu.2.2.1,hu.2.2.2,hl⟩

theorem barrier_region_threshold_bound {a d : ℝ} (h : RightBarrierRegion a d) :
    incomingThreshold d < a := by
  obtain ⟨ha,ha1,hd,c,hc,hca,U,hU⟩ := h
  have hcBound : incomingThreshold d ≤ c := by
    apply rightThreshold_le hc.le
    intro b _ hb hcb
    exact barrier_excludes_all_preparations hc hcb hb hd hU
  exact hcBound.trans_lt hca

theorem figure_threshold_brackets :
    (373/1000 : ℝ) ≤ incomingThreshold 10000 ∧ incomingThreshold 10000 ≤ 2/5 ∧
      (1/2 : ℝ) ≤ mergingThreshold 10000 ∧ mergingThreshold 10000 ≤ 51/100 := by
  obtain ⟨astar,⟨hastar,hroot⟩,_⟩ := critical_root_exists_unique
  have hu := actual_uniform_threshold_bounds hastar hroot (by norm_num : (0:ℝ)<10000)
  exact ⟨incomingThreshold_ge_invading (by norm_num) (by norm_num)
      (certified_sharp_half_lines.2.2.2 _ _ (by norm_num) le_rfl (by norm_num)),
    hu.1,hu.2.1,mergingThreshold_le_invading (by norm_num) (by norm_num)
      (merging_table_propagation.2.2.2 _ (by norm_num) _ (by norm_num))⟩

end
end Pinning.Lattice
