import Pinning.Variational
import Mathlib.Topology.Order.MonotoneConvergence

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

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

theorem balanced_well_zero_iff (u : ℝ) : balancedWell u=0 ↔ u=0 ∨ u=1 := by
  constructor
  · intro h
    have hh : u^2*(1-u)^2=0 := by dsimp [balancedWell] at h; linarith
    rcases mul_eq_zero.mp hh with h0 | h1
    · exact Or.inl (by nlinarith)
    · exact Or.inr (by nlinarith)
  · rintro (rfl | rfl) <;> norm_num [balancedWell]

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

end
end Pinning.Lattice
