import Pinning.OrderedData
import Pinning.StrictPropagation
import Pinning.SteepPropagation
import Pinning.MergingPropagation
import Pinning.UniformBarrier

set_option autoImplicit false
open MeasureTheory
namespace Pinning.Lattice
noncomputable section

/-- A profile with a capped height and zero prefix fits under any sufficiently
    high incoming tail; the initial datum need not attain the state one. -/
theorem capped_profile_below_incoming_data {P Q : Vertex → ℝ} {H : ℝ} {N : ℕ}
    (hQ : ∀ x, 0 ≤ Q x) (hP : ∀ x, P x ≤ incomingStep N x)
    (hH : ∀ x, P x ≤ H) (htail : ∀ n ≥ N, H ≤ Q (.site .incoming n)) :
    ∀ x, P x ≤ Q x := by
  intro x
  cases x with
  | junction => exact (hP _).trans (hQ _)
  | site j n =>
    cases j with
    | incoming =>
      by_cases hn : N ≤ n
      · exact (hH _).trans (htail n hn)
      · calc P (.site .incoming n) ≤ 0 := by simpa [incomingStep,hn] using hP (.site .incoming n)
             _ ≤ Q (.site .incoming n) := hQ _
    | out₁ => exact (hP _).trans (hQ _)
    | out₂ => exact (hP _).trans (hQ _)

theorem capped_profile_below_merging_data {P Q : Vertex → ℝ} {H : ℝ} {N : ℕ}
    (hQ : ∀ x, 0 ≤ Q x) (hP : ∀ x, P x ≤ mergingPreparation N N x)
    (hH : ∀ x, P x ≤ H)
    (htail : ∀ n ≥ N, H ≤ Q (.site .out₁ n) ∧ H ≤ Q (.site .out₂ n)) :
    ∀ x, P x ≤ Q x := by
  intro x
  cases x with
  | junction =>
    calc P .junction ≤ 0 := by simpa [mergingPreparation,leftPreparation] using hP .junction
         _ ≤ Q .junction := hQ _
  | site j n =>
    cases j with
    | incoming =>
      calc P (.site .incoming n) ≤ 0 := by simpa [mergingPreparation,leftPreparation] using hP (.site .incoming n)
           _ ≤ Q (.site .incoming n) := hQ _
    | out₁ =>
      by_cases hn : N ≤ n
      · exact (hH _).trans (htail n hn).1
      · calc P (.site .out₁ n) ≤ 0 := by simpa [mergingPreparation,leftPreparation,hn] using hP (.site .out₁ n)
             _ ≤ Q (.site .out₁ n) := hQ _
    | out₂ =>
      by_cases hn : N ≤ n
      · exact (hH _).trans (htail n hn).2
      · calc P (.site .out₂ n) ≤ 0 := by simpa [mergingPreparation,leftPreparation,hn] using hP (.site .out₂ n)
             _ ≤ Q (.site .out₂ n) := hQ _

theorem incoming_limit_one_exceeds_cap {Q : Vertex → ℝ} {H : ℝ} (hH : H < 1)
    (hlim : Filter.Tendsto (fun n => Q (.site .incoming n)) Filter.atTop (nhds 1)) :
    ∃ N : ℕ, ∀ n ≥ N, H ≤ Q (.site .incoming n) := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (eventually_gt_nhds hH))
  exact ⟨N,fun n hn => (hN n hn).le⟩

theorem incoming_liminf_exceeds_cap {Q : Vertex → ℝ} {H : ℝ}
    (hQ : ∀ x, 0 ≤ Q x)
    (h : H < Filter.liminf (fun n => Q (.site .incoming n)) Filter.atTop) :
    ∃ N : ℕ, ∀ n ≥ N, H ≤ Q (.site .incoming n) := by
  have hb : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n => Q (.site .incoming n)) :=
    Filter.isBoundedUnder_of ⟨0,fun n => hQ _⟩
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf h hb)
  exact ⟨N,fun n hn => (hN n hn).le⟩

theorem merging_limsups_below_cap {Q : Vertex → ℝ} {H : ℝ}
    (hQ : ∀ x, Q x ≤ 1)
    (h1 : Filter.limsup (fun n => Q (.site .out₁ n)) Filter.atTop < 1-H)
    (h2 : Filter.limsup (fun n => Q (.site .out₂ n)) Filter.atTop < 1-H) :
    ∃ N : ℕ, ∀ n ≥ N, H ≤ 1-Q (.site .out₁ n) ∧ H ≤ 1-Q (.site .out₂ n) := by
  have hb (j : Arm) : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n => Q (.site j n)) :=
    Filter.isBoundedUnder_of ⟨1,fun n => hQ _⟩
  obtain ⟨N1,hN1⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt h1 (hb .out₁))
  obtain ⟨N2,hN2⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt h2 (hb .out₂))
  refine ⟨max N1 N2,fun n hn => ?_⟩
  constructor <;> linarith [hN1 n ((le_max_left _ _).trans hn),hN2 n ((le_max_right _ _).trans hn)]

theorem merging_limits_zero_exceed_reflected_cap {Q : Vertex → ℝ} {H : ℝ} (hH : H < 1)
    (h1 : Filter.Tendsto (fun n => Q (.site .out₁ n)) Filter.atTop (nhds 0))
    (h2 : Filter.Tendsto (fun n => Q (.site .out₂ n)) Filter.atTop (nhds 0)) :
    ∃ N : ℕ, ∀ n ≥ N, H ≤ 1-Q (.site .out₁ n) ∧ H ≤ 1-Q (.site .out₂ n) := by
  obtain ⟨N1,hN1⟩ := Filter.eventually_atTop.mp
    (h1.eventually (eventually_lt_nhds (show 0 < 1-H by linarith)))
  obtain ⟨N2,hN2⟩ := Filter.eventually_atTop.mp
    (h2.eventually (eventually_lt_nhds (show 0 < 1-H by linarith)))
  refine ⟨max N1 N2,fun n hn => ?_⟩
  constructor <;> linarith [hN1 n ((le_max_left _ _).trans hn),hN2 n ((le_max_right _ _).trans hn)]

theorem invading_orbit_reflection {a d : ℝ} {Q : Vertex → ℝ}
    (h : ∃ z, IsGlobalJunctionOrbit (1-a) d (fun x => 1-Q x) z ∧
      ∀ x, Filter.Tendsto (fun t => z t x) Filter.atTop (nhds 1)) :
    ∃ u, IsGlobalJunctionOrbit a d Q u ∧
      ∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 0) := by
  obtain ⟨z,hz,hl⟩ := h
  refine ⟨fun t x => 1-z t x,⟨?_,?_,?_,?_⟩,?_⟩
  · funext x; change 1-z 0 x=Q x; rw [hz.1]; ring
  · intro x; exact continuousOn_const.sub (hz.2.1 x)
  · intro x t ht; constructor <;> linarith [(hz.2.2.1 x t ht).1,(hz.2.2.1 x t ht).2]
  · intro x t ht
    rw [residual_reflection]
    exact (hz.2.2.2 x t ht).const_sub 1
  · intro x
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (hl x)

end
end Pinning.Lattice
