import Pinning.NagumoEquation
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Semicontinuity.Basic

set_option autoImplicit false
noncomputable section
namespace Pinning.Lattice

def balancedWell (u : ℝ) : ℝ := u^2*(1-u)^2/4

def balancedActionTerm (d : ℝ) (u : ℤ → ℝ) (k : ℤ) : ℝ :=
  d/2*(u (k+1)-u k)^2+balancedWell (u k)

def balancedAction (d : ℝ) (u : ℤ → ℝ) : ENNReal :=
  ∑' k, ENNReal.ofReal (balancedActionTerm d u k)

def OrderedBalancedCrossing (u : ℤ → ℝ) : Prop :=
  (∀ k, 0 ≤ u k ∧ u k ≤ 1) ∧ Antitone u ∧ 1/2 ≤ u 0 ∧ u 1 ≤ 1/2

def balancedStep (k : ℤ) : ℝ := if k ≤ 0 then 1 else 0

theorem balanced_well_potential_identity (u : ℝ) :
    balancedWell u = -potential (1/2) u := by
  dsimp [balancedWell,potential]
  ring

theorem balanced_well_nonneg (u : ℝ) : 0 ≤ balancedWell u :=
  div_nonneg (mul_nonneg (sq_nonneg u) (sq_nonneg (1-u))) (by norm_num)

theorem balanced_action_term_nonneg {d : ℝ} (hd : 0 ≤ d) (u : ℤ → ℝ) (k : ℤ) :
    0 ≤ balancedActionTerm d u k :=
  add_nonneg (mul_nonneg (div_nonneg hd (by norm_num)) (sq_nonneg _)) (balanced_well_nonneg _)

theorem balanced_action_toReal {d : ℝ} (hd : 0 ≤ d) (u : ℤ → ℝ) :
    (balancedAction d u).toReal=∑' k, balancedActionTerm d u k := by
  unfold balancedAction
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (balanced_action_term_nonneg hd u _)]

theorem balanced_well_lower_half {u : ℝ} (_hu : 0 ≤ u) (hh : u ≤ 1/2) :
    u^2/16 ≤ balancedWell u := by
  have hs : 1/4 ≤ (1-u)^2 := by nlinarith
  have h := mul_le_mul_of_nonneg_left hs (sq_nonneg u)
  dsimp [balancedWell]
  nlinarith

theorem balanced_well_upper_half {u : ℝ} (hh : 1/2 ≤ u) (_hu : u ≤ 1) :
    (1-u)^2/16 ≤ balancedWell u := by
  have hs : 1/4 ≤ u^2 := by nlinarith
  have h := mul_le_mul_of_nonneg_right hs (sq_nonneg (1-u))
  dsimp [balancedWell]
  nlinarith

theorem balanced_step_crossing : OrderedBalancedCrossing balancedStep := by
  refine ⟨?_,?_,?_,?_⟩
  · intro k; by_cases hk : k ≤ 0 <;> simp [balancedStep,hk]
  · intro k l hkl
    by_cases hl : l ≤ 0
    · have hk : k ≤ 0 := hkl.trans hl
      simp [balancedStep,hk,hl]
    · simp only [balancedStep,ite_eq_right hl]
      split_ifs <;> norm_num
  · norm_num [balancedStep]
  · norm_num [balancedStep]

theorem balanced_step_energy (d : ℝ) :
    balancedAction d balancedStep=ENNReal.ofReal (d/2) := by
  have he : ∀ k : ℤ, balancedActionTerm d balancedStep k=if k=0 then d/2 else 0 := by
    intro k
    by_cases hk : k=0
    · subst k; norm_num [balancedActionTerm,balancedStep,balancedWell]
    · by_cases hn : k < 0
      · simp [balancedActionTerm,balancedStep,balancedWell,show k ≤ 0 by omega,
          show k+1 ≤ 0 by omega,hk]
      · simp [balancedActionTerm,balancedStep,balancedWell,show ¬ k ≤ 0 by omega,
          show ¬ k+1 ≤ 0 by omega,hk]
  unfold balancedAction
  simp_rw [he]
  simp only [apply_ite ENNReal.ofReal,ENNReal.ofReal_zero,tsum_ite_eq]

theorem balanced_action_lowerSemicontinuous (d : ℝ) : LowerSemicontinuous (balancedAction d) := by
  apply lowerSemicontinuous_tsum
  intro k
  apply Continuous.lowerSemicontinuous
  apply ENNReal.continuous_ofReal.comp
  unfold balancedActionTerm balancedWell
  fun_prop

theorem ordered_balanced_crossings_compact :
    IsCompact {u : ℤ → ℝ | OrderedBalancedCrossing u} := by
  have hbox : IsCompact {u : ℤ → ℝ | ∀ k, u k ∈ Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hm : IsClosed {u : ℤ → ℝ | Antitone u} := by
    simp only [Antitone,Set.ofPred_forall]
    exact isClosed_iInter (fun k => isClosed_iInter
      (fun l => isClosed_iInter (fun _ : k ≤ l =>
        isClosed_le (continuous_apply l) (continuous_apply k))))
  have h0 : IsClosed {u : ℤ → ℝ | (1:ℝ)/2 ≤ u 0} :=
    isClosed_le continuous_const (continuous_apply 0)
  have h1 : IsClosed {u : ℤ → ℝ | u 1 ≤ (1:ℝ)/2} :=
    isClosed_le (continuous_apply 1) continuous_const
  exact hbox.inter_right (hm.inter (h0.inter h1))

theorem finite_ordered_balanced_action_end_states {d : ℝ} {u : ℤ → ℝ}
    (hd : 0 ≤ d) (hu : OrderedBalancedCrossing u)
    (henergy : Summable (balancedActionTerm d u)) :
    Filter.Tendsto u Filter.atBot (nhds 1) ∧ Filter.Tendsto u Filter.atTop (nhds 0) := by
  have hbot : Filter.Tendsto (balancedActionTerm d u) Filter.atBot (nhds 0) :=
    henergy.tendsto_cofinite_zero.mono_left Filter.atBot_le_cofinite
  have htop : Filter.Tendsto (balancedActionTerm d u) Filter.atTop (nhds 0) :=
    henergy.tendsto_cofinite_zero.mono_left Filter.atTop_le_cofinite
  have hwell (k : ℤ) : balancedWell (u k) ≤ balancedActionTerm d u k :=
    le_add_of_nonneg_left (mul_nonneg (div_nonneg hd (by norm_num)) (sq_nonneg _))
  constructor
  · apply tendsto_order.2
    constructor
    · intro r hr
      have heps : 0 < (1-r)^2/16 := div_pos (sq_pos_of_pos (by linarith)) (by norm_num)
      filter_upwards [hbot.eventually (eventually_lt_nhds heps),
        Filter.eventually_le_atBot (0:ℤ)] with k hk hk0
      have hh : 1/2 ≤ u k := hu.2.2.1.trans (hu.2.1 hk0)
      have hb := (balanced_well_upper_half hh (hu.1 k).2).trans (hwell k)
      by_contra hn
      have hsq : (1-r)^2 ≤ (1-u k)^2 := by nlinarith [hu.1 k]
      linarith
    · intro r hr
      exact Filter.Eventually.of_forall (fun k => (hu.1 k).2.trans_lt hr)
  · apply tendsto_order.2
    constructor
    · intro r hr
      exact Filter.Eventually.of_forall (fun k => hr.trans_le (hu.1 k).1)
    · intro r hr
      have heps : 0 < r^2/16 := div_pos (sq_pos_of_pos hr) (by norm_num)
      filter_upwards [htop.eventually (eventually_lt_nhds heps),
        Filter.eventually_ge_atTop (1:ℤ)] with k hk hk1
      have hh : u k ≤ 1/2 := (hu.2.1 hk1).trans hu.2.2.2
      have hb := (balanced_well_lower_half (hu.1 k).1 hh).trans (hwell k)
      by_contra hn
      have hsq : r^2 ≤ (u k)^2 := by nlinarith [hu.1 k]
      linarith

theorem balanced_action_integer_translate (d : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    balancedAction d (fun k => u (k+j))=balancedAction d u := by
  have he : ∀ k, balancedActionTerm d (fun k => u (k+j)) k=balancedActionTerm d u (k+j) := by
    intro k
    simp only [balancedActionTerm,show k+1+j=k+j+1 by omega]
  unfold balancedAction
  simp_rw [he]
  exact (Equiv.addRight j).tsum_eq (fun k => ENNReal.ofReal (balancedActionTerm d u k))

theorem balanced_connection_crossing {u : ℤ → ℝ}
    (hl : Filter.Tendsto u Filter.atBot (nhds 1))
    (hr : Filter.Tendsto u Filter.atTop (nhds 0)) :
    ∃ j : ℤ, 1/2 ≤ u j ∧ u (j+1) < 1/2 := by
  obtain ⟨L,hL⟩ := Filter.eventually_atBot.mp
    (hl.eventually (eventually_gt_nhds (by norm_num : (1:ℝ)/2 < 1)))
  obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp
    (hr.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨j,hj,hmax⟩ := Int.exists_greatest_of_bdd
    (P:=fun k => 1/2 ≤ u k)
    ⟨J,by
      intro k hk
      by_contra hn
      have hh := hJ k (by omega)
      linarith⟩ ⟨L,(hL L le_rfl).le⟩
  refine ⟨j,hj,?_⟩
  by_contra hn
  have h := hmax (j+1) (le_of_not_gt hn)
  omega

theorem ordered_balanced_minimum_without_anchor {d : ℝ} {s : ℤ → ℝ}
    (hmin : ∀ v : ℤ → ℝ, OrderedBalancedCrossing v → balancedAction d s ≤ balancedAction d v)
    {u : ℤ → ℝ} (hur : ∀ k, 0 ≤ u k ∧ u k ≤ 1) (hum : Antitone u)
    (hul : Filter.Tendsto u Filter.atBot (nhds 1))
    (hurgt : Filter.Tendsto u Filter.atTop (nhds 0)) :
    balancedAction d s ≤ balancedAction d u := by
  obtain ⟨j,hj,hj1⟩ := balanced_connection_crossing hul hurgt
  have hc : OrderedBalancedCrossing (fun k => u (k+j)) := by
    refine ⟨fun k => hur _,?_,?_,?_⟩
    · intro k l hkl
      exact hum (by omega)
    · simpa using hj
    · simpa [add_comm] using hj1.le
  simpa only [balanced_action_integer_translate] using hmin _ hc

theorem ordered_balanced_real_action_minimum {d : ℝ} {s v : ℤ → ℝ}
    (hd : 0 ≤ d)
    (hmin : ∀ u : ℤ → ℝ, OrderedBalancedCrossing u → balancedAction d s ≤ balancedAction d u)
    (hvr : ∀ k, 0 ≤ v k ∧ v k ≤ 1) (hvm : Antitone v)
    (hvl : Filter.Tendsto v Filter.atBot (nhds 1))
    (hvrgt : Filter.Tendsto v Filter.atTop (nhds 0))
    (hvsum : Summable (balancedActionTerm d v)) :
    (∑' k, balancedActionTerm d s k) ≤ ∑' k, balancedActionTerm d v k := by
  have h := ENNReal.toReal_mono hvsum.tsum_ofReal_ne_top
    (ordered_balanced_minimum_without_anchor hmin hvr hvm hvl hvrgt)
  change (balancedAction d s).toReal ≤ (balancedAction d v).toReal at h
  simpa only [balanced_action_toReal hd] using h

/-- The compact, ordered and integer-anchored variational construction.
    Unrestricted minimality and the stationary equation are not conclusions
    of this theorem. -/
theorem exists_ordered_balanced_action_minimizer {d : ℝ} (hd : 0 ≤ d) :
    ∃ s : ℤ → ℝ, OrderedBalancedCrossing s ∧
      Summable (balancedActionTerm d s) ∧
      (∀ v : ℤ → ℝ, OrderedBalancedCrossing v → balancedAction d s ≤ balancedAction d v) ∧
      (∑' k, balancedActionTerm d s k) ≤ d/2 ∧
      Filter.Tendsto s Filter.atBot (nhds 1) ∧ Filter.Tendsto s Filter.atTop (nhds 0) := by
  obtain ⟨s,hs,hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    (s := {u : ℤ → ℝ | OrderedBalancedCrossing u})
    ⟨balancedStep,balanced_step_crossing⟩ ordered_balanced_crossings_compact
    ((balanced_action_lowerSemicontinuous d).lowerSemicontinuousOn _)
  have hbound : balancedAction d s ≤ ENNReal.ofReal (d/2) := by
    have h := hmin balanced_step_crossing
    change balancedAction d s ≤ balancedAction d balancedStep at h
    rwa [balanced_step_energy] at h
  have hfinite : balancedAction d s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hsum : Summable (balancedActionTerm d s) := by
    have h := ENNReal.summable_toReal hfinite
    simpa only [ENNReal.toReal_ofReal (balanced_action_term_nonneg hd s _)] using h
  have hreal : (∑' k, balancedActionTerm d s k) ≤ d/2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [balancedAction,ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at h
    simpa only [ENNReal.toReal_ofReal (balanced_action_term_nonneg hd s _),
      ENNReal.toReal_ofReal (show 0 ≤ d/2 by positivity)] using h
  obtain ⟨hleft,hright⟩ := finite_ordered_balanced_action_end_states hd hs hsum
  exact ⟨s,hs,hsum,fun v hv => hmin hv,hreal,hleft,hright⟩

/-- This minimum is global among all nonincreasing connecting profiles;
    the integer crossing anchor imposes no restriction on competitors. -/
theorem exists_ordered_global_balanced_minimizer {d : ℝ} (hd : 0 ≤ d) :
    ∃ s : ℤ → ℝ, OrderedBalancedCrossing s ∧ Summable (balancedActionTerm d s) ∧
      (∑' k, balancedActionTerm d s k) ≤ d/2 ∧
      Filter.Tendsto s Filter.atBot (nhds 1) ∧ Filter.Tendsto s Filter.atTop (nhds 0) ∧
      (∀ v : ℤ → ℝ, (∀ k, 0 ≤ v k ∧ v k ≤ 1) → Antitone v →
        Filter.Tendsto v Filter.atBot (nhds 1) → Filter.Tendsto v Filter.atTop (nhds 0) →
          balancedAction d s ≤ balancedAction d v) := by
  obtain ⟨s,hs,hsum,hmin,hbound,hl,hr⟩ := exists_ordered_balanced_action_minimizer hd
  exact ⟨s,hs,hsum,hbound,hl,hr,fun _ hvr hvm hvl hvrgt =>
    ordered_balanced_minimum_without_anchor hmin hvr hvm hvl hvrgt⟩

end Pinning.Lattice
