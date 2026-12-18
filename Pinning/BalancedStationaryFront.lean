import Pinning.BalancedAction

set_option autoImplicit false
noncomputable section
namespace Pinning.Lattice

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

theorem antitone_level_left_endpoint {u : ℤ → ℝ} {c : ℝ} (hm : Antitone u)
    (hl : Filter.Tendsto u Filter.atBot (nhds 1)) (hc : c < 1)
    (k : ℤ) (hk : u k=c) :
    ∃ L : ℤ, L ≤ k ∧ u L=c ∧ c < u (L-1) := by
  obtain ⟨N,hN⟩ := Filter.eventually_atBot.mp (hl.eventually (eventually_gt_nhds hc))
  obtain ⟨L,hL,hleast⟩ := Int.exists_least_of_bdd (P:=fun j => u j ≤ c)
    ⟨N,by
      intro j hj
      by_contra hn
      have h := hN j (by omega)
      linarith⟩ ⟨k,hk.le⟩
  have hLk : L ≤ k := hleast k hk.le
  have he : u L=c := le_antisymm hL (by simpa only [hk] using hm hLk)
  refine ⟨L,hLk,he,?_⟩
  by_contra hn
  have h := hleast (L-1) (le_of_not_gt hn)
  omega

theorem antitone_level_right_endpoint {u : ℤ → ℝ} {c : ℝ} (hm : Antitone u)
    (hr : Filter.Tendsto u Filter.atTop (nhds 0)) (hc : 0 < c)
    (k : ℤ) (hk : u k=c) :
    ∃ R : ℤ, k ≤ R ∧ u R=c ∧ u (R+1) < c := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hr.eventually (eventually_lt_nhds hc))
  obtain ⟨R,hR,hgreatest⟩ := Int.exists_greatest_of_bdd (P:=fun j => c ≤ u j)
    ⟨N,by
      intro j hj
      by_contra hn
      have h := hN j (by omega)
      linarith⟩ ⟨k,hk.ge⟩
  have hkR : k ≤ R := hgreatest k hk.ge
  have he : u R=c := le_antisymm (by simpa only [hk] using hm hkR) hR
  refine ⟨R,hkR,he,?_⟩
  by_contra hn
  have h := hgreatest (R+1) (le_of_not_gt hn)
  omega

theorem ordered_variation_left_residual_nonpos {d : ℝ} {u : ℤ → ℝ} (hm : Antitone u)
    (hvi : ∀ k t, t ∈ Set.Icc (u (k+1)) (u (k-1)) →
      0 ≤ (-lineResidual (1/2) d u k)*(t-u k)) (k : ℤ) (hk : u k < u (k-1)) :
    lineResidual (1/2) d u k ≤ 0 := by
  have h := hvi k (u (k-1)) ⟨hm (by omega),le_rfl⟩
  by_contra hn
  have hneg := mul_neg_of_neg_of_pos (neg_neg_of_pos (lt_of_not_ge hn)) (sub_pos.mpr hk)
  exact (not_lt_of_ge h) hneg

theorem ordered_variation_right_residual_nonneg {d : ℝ} {u : ℤ → ℝ} (hm : Antitone u)
    (hvi : ∀ k t, t ∈ Set.Icc (u (k+1)) (u (k-1)) →
      0 ≤ (-lineResidual (1/2) d u k)*(t-u k)) (k : ℤ) (hk : u (k+1) < u k) :
    0 ≤ lineResidual (1/2) d u k := by
  have h := hvi k (u (k+1)) ⟨le_rfl,hm (by omega)⟩
  by_contra hn
  have hneg := mul_neg_of_pos_of_neg (neg_pos.mpr (lt_of_not_ge hn)) (sub_neg.mpr hk)
  exact (not_lt_of_ge h) hneg

theorem ordered_balanced_minimizer_strict_range {d : ℝ} {u : ℤ → ℝ}
    (hd : 0 < d) (hu : ∀ k, 0 ≤ u k ∧ u k ≤ 1) (hm : Antitone u)
    (hl : Filter.Tendsto u Filter.atBot (nhds 1))
    (hr : Filter.Tendsto u Filter.atTop (nhds 0))
    (hvi : ∀ k t, t ∈ Set.Icc (u (k+1)) (u (k-1)) →
      0 ≤ (-lineResidual (1/2) d u k)*(t-u k)) : ∀ k, 0 < u k ∧ u k < 1 := by
  intro k
  constructor
  · by_contra hn
    have hk : u k=0 := le_antisymm (le_of_not_gt hn) (hu k).1
    obtain ⟨L,_,hL,hprev⟩ := antitone_level_left_endpoint hm hl (by norm_num) k hk
    have hnext : u (L+1)=0 := le_antisymm (by simpa only [hL] using hm (show L ≤ L+1 by omega)) (hu _).1
    have hres := ordered_variation_left_residual_nonpos hm hvi L (by simpa only [hL] using hprev)
    simp only [lineResidual,stationaryResidual,hL,hnext,f,zero_mul,mul_zero,sub_zero,add_zero] at hres
    exact (not_le_of_gt (mul_pos hd hprev)) hres
  · by_contra hn
    have hk : u k=1 := le_antisymm (hu k).2 (le_of_not_gt hn)
    obtain ⟨R,_,hR,hnext⟩ := antitone_level_right_endpoint hm hr (by norm_num) k hk
    have hprev : u (R-1)=1 := le_antisymm (hu _).2 (by simpa only [hR] using hm (show R-1 ≤ R by omega))
    have hres := ordered_variation_right_residual_nonneg hm hvi R (by simpa only [hR] using hnext)
    have he : lineResidual (1/2) d u R=d*(u (R+1)-1) := by
      simp only [lineResidual,stationaryResidual,hR,hprev,f,sub_self,mul_zero]
      ring
    rw [he] at hres
    exact (not_lt_of_ge hres) (mul_neg_of_pos_of_neg hd (sub_neg.mpr hnext))

theorem ordered_balanced_minimizer_strict_step {d : ℝ} {u : ℤ → ℝ}
    (hd : 0 < d) (hu : ∀ k, 0 < u k ∧ u k < 1) (hm : Antitone u)
    (hl : Filter.Tendsto u Filter.atBot (nhds 1))
    (hr : Filter.Tendsto u Filter.atTop (nhds 0))
    (hvi : ∀ k t, t ∈ Set.Icc (u (k+1)) (u (k-1)) →
      0 ≤ (-lineResidual (1/2) d u k)*(t-u k)) : ∀ k, u (k+1) < u k := by
  intro k
  by_contra hn
  have he : u (k+1)=u k := le_antisymm (hm (by omega)) (le_of_not_gt hn)
  obtain ⟨L,hLk,hL,hprev⟩ := antitone_level_left_endpoint hm hl (hu k).2 k rfl
  obtain ⟨R,hkR,hR,hnext⟩ := antitone_level_right_endpoint hm hr (hu k).1 (k+1) he
  have hLn : u (L+1)=u k := le_antisymm
    (by simpa only [hL] using hm (show L ≤ L+1 by omega))
    (by simpa only [he] using hm (show L+1 ≤ k+1 by omega))
  have hRp : u (R-1)=u k := le_antisymm
    (hm (show k ≤ R-1 by omega))
    (by simpa only [hR] using hm (show R-1 ≤ R by omega))
  have hresL := ordered_variation_left_residual_nonpos hm hvi L (by simpa only [hL] using hprev)
  have hresR := ordered_variation_right_residual_nonneg hm hvi R (by simpa only [hR] using hnext)
  have hgap := mul_pos hd (show 0 < u (L-1)-u (R+1) by linarith)
  simp only [lineResidual,stationaryResidual,hL,hLn] at hresL
  simp only [lineResidual,stationaryResidual,hR,hRp] at hresR
  nlinarith

/-- A minimum among ordered connections already satisfies every stationary
    equation; this conclusion does not presume unrestricted minimality. -/
theorem exists_balanced_stationary_front {d : ℝ} (hd : 0 < d) :
    ∃ s : ℤ → ℝ, (∀ k, 0 < s k ∧ s k < 1) ∧ Antitone s ∧
      (∀ k, s (k+1) < s k) ∧ (∀ k, lineResidual (1/2) d s k=0) ∧
      Summable (balancedActionTerm d s) ∧ (∑' k, balancedActionTerm d s k) ≤ d/2 ∧
      Filter.Tendsto s Filter.atBot (nhds 1) ∧ Filter.Tendsto s Filter.atTop (nhds 0) ∧
      (∀ v : ℤ → ℝ, (∀ k, 0 ≤ v k ∧ v k ≤ 1) → Antitone v →
        Filter.Tendsto v Filter.atBot (nhds 1) → Filter.Tendsto v Filter.atTop (nhds 0) →
        Summable (balancedActionTerm d v) →
          (∑' k, balancedActionTerm d s k) ≤ ∑' k, balancedActionTerm d v k) := by
  obtain ⟨s,hs,hsum,hbound,hl,hr,hmin⟩ := exists_ordered_global_balanced_minimizer hd.le
  have hcm := ordered_balanced_coordinate_minimum hd.le hs.1 hs.2.1 hl hr hsum hmin
  have hvi : ∀ k t, t ∈ Set.Icc (s (k+1)) (s (k-1)) →
      0 ≤ (-lineResidual (1/2) d s k)*(t-s k) :=
    fun k _ ht => ordered_balanced_coordinate_variational_inequality hs.2.1 hcm k ht
  have hstrict := ordered_balanced_minimizer_strict_range hd hs.1 hs.2.1 hl hr hvi
  have hstep := ordered_balanced_minimizer_strict_step hd hstrict hs.2.1 hl hr hvi
  refine ⟨s,hstrict,hs.2.1,hstep,?_,hsum,hbound,hl,hr,?_⟩
  · intro k
    apply le_antisymm (ordered_variation_left_residual_nonpos hs.2.1 hvi k ?_)
      (ordered_variation_right_residual_nonneg hs.2.1 hvi k (hstep k))
    simpa only [sub_add_cancel] using hstep (k-1)
  · intro v hvr hvm hvl hvrgt hvsum
    have h := ENNReal.toReal_mono hvsum.tsum_ofReal_ne_top (hmin v hvr hvm hvl hvrgt)
    change (balancedAction d s).toReal ≤ (balancedAction d v).toReal at h
    simpa only [balanced_action_toReal hd.le] using h

end Pinning.Lattice
