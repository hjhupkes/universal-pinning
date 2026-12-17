import Pinning.OrderedBalancedMinimizer
import Pinning.Euler
import Pinning.SignedLineGeometry

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem ordered_line_coordinate_update {u : ℤ → ℝ} (hm : Antitone u) (k : ℤ) {t : ℝ}
    (ht : t ∈ Set.Icc (u (k+1)) (u (k-1))) : Antitone (Function.update u k t) := by
  intro i j hij
  by_cases hi : i=k
  · subst i
    by_cases hj : j=k
    · subst j; rfl
    · rw [Function.update_self,Function.update_of_ne hj]
      exact (hm (show k+1 ≤ j by omega)).trans ht.1
  · by_cases hj : j=k
    · subst j
      rw [Function.update_self,Function.update_of_ne hi]
      exact ht.2.trans (hm (show i ≤ k-1 by omega))
    · simpa only [Function.update_of_ne hi,Function.update_of_ne hj] using hm hij

theorem balanced_coordinate_energy_difference {d : ℝ} {u : ℤ → ℝ}
    (hsum : Summable (balancedActionTerm d u)) (k : ℤ) (t : ℝ) :
    Summable (balancedActionTerm d (Function.update u k t)) ∧
    (∑' j, balancedActionTerm d (Function.update u k t) j)-(∑' j, balancedActionTerm d u j)=
      coordinateEnergy (1/2) d (u (k-1)) (u (k+1)) t-
        coordinateEnergy (1/2) d (u (k-1)) (u (k+1)) (u k) := by
  have hsame : ∀ j : ℤ, j ≠ k-1 → j ≠ k →
      balancedActionTerm d (Function.update u k t) j=balancedActionTerm d u j := by
    intro j hj hk
    simp only [balancedActionTerm,Function.update_of_ne hk,
      Function.update_of_ne (show j+1 ≠ k by omega)]
  have hdiff : Summable (fun j => balancedActionTerm d (Function.update u k t) j-balancedActionTerm d u j) := by
    apply summable_of_ne_finset_zero (s:={k-1,k})
    intro j hj
    have h1 : j ≠ k-1 := by simpa using fun h => hj (by simp [h])
    have h2 : j ≠ k := by simpa using fun h => hj (by simp [h])
    rw [hsame j h1 h2,sub_self]
  have hu : Summable (balancedActionTerm d (Function.update u k t)) := by
    convert hdiff.add hsum using 1
    funext j
    ring
  refine ⟨hu,?_⟩
  rw [← hu.tsum_sub hsum]
  rw [tsum_eq_sum (s:={k-1,k}) (fun j hj => by
    have h1 : j ≠ k-1 := by intro h; apply hj; simp [h]
    have h2 : j ≠ k := by intro h; apply hj; simp [h]
    rw [hsame j h1 h2,sub_self])]
  rw [Finset.sum_pair (show k-1 ≠ k by omega)]
  simp only [balancedActionTerm,balanced_well_potential_identity,coordinateEnergy,
    show k-1+1=k by omega,Function.update_self,
    Function.update_of_ne (show k-1 ≠ k by omega),Function.update_of_ne (show k+1 ≠ k by omega)]
  ring

theorem ordered_balanced_coordinate_minimum {d : ℝ} {u : ℤ → ℝ}
    (hd : 0 ≤ d) (hur : ∀ k, 0 ≤ u k ∧ u k ≤ 1) (hum : Antitone u)
    (hul : Filter.Tendsto u Filter.atBot (nhds 1))
    (hurgt : Filter.Tendsto u Filter.atTop (nhds 0))
    (hsum : Summable (balancedActionTerm d u))
    (hmin : ∀ v : ℤ → ℝ, (∀ k, 0 ≤ v k ∧ v k ≤ 1) → Antitone v →
      Filter.Tendsto v Filter.atBot (nhds 1) → Filter.Tendsto v Filter.atTop (nhds 0) →
        balancedAction d u ≤ balancedAction d v) (k : ℤ) :
    IsMinOn (coordinateEnergy (1/2) d (u (k-1)) (u (k+1)))
      (Set.Icc (u (k+1)) (u (k-1))) (u k) := by
  intro t ht
  let v := Function.update u k t
  have hvr : ∀ j, 0 ≤ v j ∧ v j ≤ 1 := by
    intro j
    by_cases hj : j=k
    · subst j
      simp only [v,Function.update_self]
      exact ⟨(hur (k+1)).1.trans ht.1,ht.2.trans (hur (k-1)).2⟩
    · simpa only [v,Function.update_of_ne hj] using hur j
  have hvl : Filter.Tendsto v Filter.atBot (nhds 1) := hul.congr'
    (Filter.eventually_atBot.mpr ⟨k-1,fun j hj => by
      simp only [v,Function.update_of_ne (show j ≠ k by omega)]⟩)
  have hvrgt : Filter.Tendsto v Filter.atTop (nhds 0) := hurgt.congr'
    (Filter.eventually_atTop.mpr ⟨k+1,fun j hj => by
      simp only [v,Function.update_of_ne (show j ≠ k by omega)]⟩)
  obtain ⟨hvsum,hdiff⟩ := balanced_coordinate_energy_difference hsum k t
  have hle := ENNReal.toReal_mono hvsum.tsum_ofReal_ne_top
    (hmin v hvr (ordered_line_coordinate_update hum k ht) hvl hvrgt)
  change (balancedAction d u).toReal ≤ (balancedAction d v).toReal at hle
  rw [balanced_action_toReal hd,balanced_action_toReal hd] at hle
  change coordinateEnergy (1/2) d (u (k-1)) (u (k+1)) (u k) ≤
    coordinateEnergy (1/2) d (u (k-1)) (u (k+1)) t
  linarith

theorem ordered_balanced_coordinate_variational_inequality {d : ℝ} {u : ℤ → ℝ}
    (hm : Antitone u)
    (hmin : ∀ k, IsMinOn (coordinateEnergy (1/2) d (u (k-1)) (u (k+1)))
      (Set.Icc (u (k+1)) (u (k-1))) (u k)) (k : ℤ) {t : ℝ}
    (ht : t ∈ Set.Icc (u (k+1)) (u (k-1))) :
    0 ≤ (-lineResidual (1/2) d u k)*(t-u k) := by
  have hk : u k ∈ Set.Icc (u (k+1)) (u (k-1)) := ⟨hm (by omega),hm (by omega)⟩
  have htan := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_Icc (𝕜:=ℝ) (u (k+1)) (u (k-1))).segment_subset hk ht)
  have h := (hmin k).isLocalMinOn.hasFDerivWithinAt_nonneg
    (coordinateEnergy_derivative (1/2) d (u (k-1)) (u (k+1)) (u k)).hasFDerivAt.hasFDerivWithinAt htan
  simpa only [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm,lineResidual] using h

end
end Pinning.Lattice
