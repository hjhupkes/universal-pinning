import Pinning.Energy
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def AdmissibleLayer (Z : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ Z n ∧ Z n ≤ 1) ∧ Z 0 = 0

def extendedEnergy (beta d : ℝ) (Z : ℕ → ℝ) : ENNReal :=
  ∑' n, ENNReal.ofReal (energyTerm beta d Z n)

def trialLayer (n : ℕ) : ℝ := if n = 0 then 0 else 1

theorem energyTerm_nonneg {beta d : ℝ} {Z : ℕ → ℝ} (hb : beta < 1/2)
    (hd : 0 ≤ d) (hrange : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1) (n : ℕ) :
    0 ≤ energyTerm beta d Z n := by
  have hgap := potential_gap_coercive hb (hrange (n+1)).1
  have hc : 0 ≤ (1-2*beta)/12 := by linarith
  have hp := mul_nonneg hc (sq_nonneg (1-Z (n+1)))
  have hk := mul_nonneg (div_nonneg hd (by norm_num : (0:ℝ)≤2))
    (sq_nonneg (Z (n+1)-Z n))
  dsimp [energyTerm]
  linarith

theorem admissible_layers_compact : IsCompact {Z : ℕ → ℝ | AdmissibleLayer Z} := by
  have hbox : IsCompact {Z : ℕ → ℝ | ∀ n, Z n ∈ Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hzero : IsClosed {Z : ℕ → ℝ | Z 0 = 0} :=
    isClosed_eq (continuous_apply 0) continuous_const
  exact hbox.inter_right hzero

theorem extendedEnergy_lowerSemicontinuous (beta d : ℝ) :
    LowerSemicontinuous (extendedEnergy beta d) := by
  apply lowerSemicontinuous_tsum
  intro n
  apply Continuous.lowerSemicontinuous
  apply ENNReal.continuous_ofReal.comp
  unfold energyTerm potential
  fun_prop

theorem trialLayer_energy (beta d : ℝ) :
    AdmissibleLayer trialLayer ∧ extendedEnergy beta d trialLayer = ENNReal.ofReal (d/2) := by
  constructor
  · constructor
    · intro n; by_cases hn : n=0 <;> simp [trialLayer, hn]
    · simp [trialLayer]
  · have ht : ∀ n, energyTerm beta d trialLayer n = if n=0 then d/2 else 0 := by
      intro n
      cases n with
      | zero => simp [energyTerm, trialLayer]
      | succ n => simp [energyTerm, trialLayer]
    unfold extendedEnergy
    simp_rw [ht]
    simp only [apply_ite ENNReal.ofReal, ENNReal.ofReal_zero, tsum_ite_eq]

theorem extendedEnergy_toReal {beta d : ℝ} {Z : ℕ → ℝ} (hb : beta < 1/2)
    (hd : 0 ≤ d) (hrange : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1) :
    (extendedEnergy beta d Z).toReal = ∑' n, energyTerm beta d Z n := by
  unfold extendedEnergy
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (energyTerm_nonneg hb hd hrange _)]

/-- The compactness and lower semicontinuity step for the actual manuscript energy.
    Finiteness and the limit at infinity are conclusions, not hypotheses. -/
theorem exists_finite_energy_minimizer {beta d : ℝ} (hb : beta < 1/2) (hd : 0 ≤ d) :
    ∃ Z : ℕ → ℝ, AdmissibleLayer Z ∧ Summable (energyTerm beta d Z) ∧
      (∀ W, AdmissibleLayer W → extendedEnergy beta d Z ≤ extendedEnergy beta d W) ∧
      (∑' n, energyTerm beta d Z n) ≤ d/2 ∧
      Filter.Tendsto Z Filter.atTop (nhds 1) := by
  obtain ⟨Z, hZ, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    (s := {Z : ℕ → ℝ | AdmissibleLayer Z})
    ⟨trialLayer, (trialLayer_energy beta d).1⟩ admissible_layers_compact
    ((extendedEnergy_lowerSemicontinuous beta d).lowerSemicontinuousOn _)
  have hbound : extendedEnergy beta d Z ≤ ENNReal.ofReal (d/2) := by
    have ht : extendedEnergy beta d Z ≤ extendedEnergy beta d trialLayer :=
      hmin (trialLayer_energy beta d).1
    rw [(trialLayer_energy beta d).2] at ht
    exact ht
  have hfinite : extendedEnergy beta d Z ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hs : Summable (energyTerm beta d Z) := by
    have h := ENNReal.summable_toReal hfinite
    simpa only [ENNReal.toReal_ofReal (energyTerm_nonneg hb hd hZ.1 _)] using h
  refine ⟨Z, hZ, hs, fun W hW => hmin hW, ?_, finite_halfline_energy_limit hb hd hZ.1 hs⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [extendedEnergy_toReal hb hd hZ.1, ENNReal.toReal_ofReal (div_nonneg hd (by norm_num))] at hreal
  exact hreal

end
end Pinning.Lattice
