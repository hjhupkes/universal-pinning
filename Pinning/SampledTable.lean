import Pinning.SampledTailOrder
import Pinning.Arithmetic

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def quarterExpUpper (x : ℝ) : ℝ :=
  (∑ m ∈ Finset.range 12, (x/4)^m/(m.factorial:ℝ))+
    (x/4)^12*13/((Nat.factorial 12:ℝ)*12)

theorem exponential_upper_by_quarter {x E : ℝ}
    (hx₀ : 0 ≤ x) (hx₁ : x/4 ≤ 1) (hE : (quarterExpUpper x)^4 ≤ E) : Real.exp x ≤ E := by
  have h := Real.exp_bound' (show 0 ≤ x/4 by positivity) hx₁ (show 0 < (12:ℕ) by omega)
  have hbound : Real.exp (x/4) ≤ quarterExpUpper x := by
    convert h using 1 <;> norm_num [quarterExpUpper]
  have hp := pow_le_pow_left₀ (Real.exp_pos (x/4)).le hbound 4
  have heq : (Real.exp (x/4))^4=Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [heq] at hp
  exact hp.trans hE

theorem sampleL_upper_by_squares {b L : ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hL : 0 ≤ L)
    (hlo : 1-b ≤ (b*L)^2) (hhi : b ≤ ((1-b)*L)^2) : sampleL b ≤ L := by
  apply max_le
  · apply (div_le_iff₀ hb₀).mpr
    have h := Real.sqrt_le_iff.mpr ⟨by positivity,hlo⟩
    nlinarith
  · apply (div_le_iff₀ (show 0 < 1-b by linarith)).mpr
    have h := Real.sqrt_le_iff.mpr ⟨by positivity,hhi⟩
    nlinarith

theorem sampleKappa_lower_by_squares {b lo hi : ℝ}
    (hlo₀ : 0 ≤ lo) (hhi₀ : 0 ≤ hi)
    (hlo : lo^2 ≤ -2*potential b b)
    (hhi : 2*(potential b 1-potential b b) ≤ hi^2) :
    2*lo-hi ≤ sampleKappa b := by
  have hrad : 0 ≤ -2*potential b b := (sq_nonneg lo).trans hlo
  have hsq := Real.sq_sqrt hrad
  have hnonneg := Real.sqrt_nonneg (-2*potential b b)
  have hlower : lo ≤ Real.sqrt (-2*potential b b) := by nlinarith
  have hupper := Real.sqrt_le_iff.mpr ⟨hhi₀,hhi⟩
  unfold sampleKappa
  linarith

theorem sampleD_upper_certificate {b c D L K E k : ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hbc : b < c) (hD : 1 ≤ D)
    (hL : sampleL b ≤ L) (hK : sampleK b ≤ K) (hE : Real.exp L ≤ E)
    (hk₀ : 0 < k) (hk : k ≤ sampleKappa b)
    (hcore : K*E ≤ 12*(c-b)*D) (hhub : 1 ≤ 2*k*D) : sampleD b c ≤ D := by
  have hK₀ : 0 ≤ K := (sampleK_nonneg hb₀ hb₁).trans hK
  have hkap : 0 < sampleKappa b := hk₀.trans_le hk
  have hprod : sampleK b*Real.exp (sampleL b) ≤ K*E := by
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL)
      (sampleK_nonneg hb₀ hb₁)).trans
      ((mul_le_mul_of_nonneg_right hK (Real.exp_pos L).le).trans
        (mul_le_mul_of_nonneg_left hE hK₀))
  unfold sampleD
  refine max_le hD (max_le ?_ ?_)
  · apply (div_le_iff₀ (show 0 < 12*(c-b) by linarith)).mpr
    nlinarith
  · apply (div_le_iff₀ (show 0 < 2*sampleKappa b by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ D by linarith)]

theorem sampled_table_row1 : sampleD (39/100) (79/200) ≤ 595 := by
  apply sampleD_upper_certificate (L:=20027/10000) (K:=9633/2000)
    (E:=741/100) (k:=1/50) <;> try norm_num [sampleK]
  · apply sampleL_upper_by_squares <;> norm_num
  · apply exponential_upper_by_quarter <;> norm_num [quarterExpUpper,Finset.sum_range_succ,Nat.factorial]
  · have h := sampleKappa_lower_by_squares (b:=(39/100:ℝ))
      (lo:=(126/1000:ℝ)) (hi:=(23/100:ℝ)) (by norm_num) (by norm_num)
      (by norm_num [potential]) (by norm_num [potential])
    linarith

theorem sampled_table_row2 : sampleD (2/5) (33/80) ≤ 213 := by
  apply sampleD_upper_certificate (L:=3873/2000) (K:=23/5)
    (E:=1387/200) (k:=1/50) <;> try norm_num [sampleK]
  · apply sampleL_upper_by_squares <;> norm_num
  · apply exponential_upper_by_quarter <;> norm_num [quarterExpUpper,Finset.sum_range_succ,Nat.factorial]
  · have h := sampleKappa_lower_by_squares (b:=(2/5:ℝ))
      (lo:=(13/100:ℝ)) (hi:=(9/40:ℝ)) (by norm_num) (by norm_num)
      (by norm_num [potential]) (by norm_num [potential])
    linarith

theorem sampled_table_row3 : sampleD (21/50) (87/200) ≤ 144 := by
  apply sampleD_upper_certificate (L:=18133/10000) (K:=1051/250)
    (E:=6131/1000) (k:=1/50) <;> try norm_num [sampleK]
  · apply sampleL_upper_by_squares <;> norm_num
  · apply exponential_upper_by_quarter <;> norm_num [quarterExpUpper,Finset.sum_range_succ,Nat.factorial]
  · have h := sampleKappa_lower_by_squares (b:=(21/50:ℝ))
      (lo:=(139/1000:ℝ)) (hi:=(43/200:ℝ)) (by norm_num) (by norm_num)
      (by norm_num [potential]) (by norm_num [potential])
    linarith

theorem sampled_table_row4 : sampleD (11/25) (183/400) ≤ 101 := by
  apply sampleD_upper_certificate (L:=1063/625) (K:=3851/1000)
    (E:=5479/1000) (k:=1/50) <;> try norm_num [sampleK]
  · apply sampleL_upper_by_squares <;> norm_num
  · apply exponential_upper_by_quarter <;> norm_num [quarterExpUpper,Finset.sum_range_succ,Nat.factorial]
  · have h := sampleKappa_lower_by_squares (b:=(11/25:ℝ))
      (lo:=(37/250:ℝ)) (hi:=(103/500:ℝ)) (by norm_num) (by norm_num)
      (by norm_num [potential]) (by norm_num [potential])
    linarith

theorem exponential_lower_by_series {x E : ℝ} (hx : 0 ≤ x)
    (hE : E ≤ ∑ m ∈ Finset.range 18, x^m/(m.factorial:ℝ)) : E ≤ Real.exp x :=
  hE.trans (Real.sum_le_exp_of_nonneg hx 18)

theorem sampleL_lower_by_square {b L : ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hL : 0 ≤ L) (hsq : (b*L)^2 ≤ 1-b) : L ≤ sampleL b := by
  have hs := Real.sq_sqrt (show 0 ≤ 1-b by linarith)
  have hn := Real.sqrt_nonneg (1-b)
  have hbound : b*L ≤ Real.sqrt (1-b) := by nlinarith
  exact ((le_div_iff₀ hb₀).mpr (by nlinarith)).trans (le_max_left _ _)

theorem sampleD_lower_certificate {b c D L K E : ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hbc : b < c)
    (hL : L ≤ sampleL b) (hK : K ≤ sampleK b) (hE : E ≤ Real.exp L)
    (hE₀ : 0 ≤ E) (hcore : 12*(c-b)*D < K*E) : D < sampleD b c := by
  have hprod : K*E ≤ sampleK b*Real.exp (sampleL b) :=
    (mul_le_mul_of_nonneg_right hK hE₀).trans
      (mul_le_mul_of_nonneg_left (hE.trans (Real.exp_le_exp.mpr hL))
        (sampleK_nonneg hb₀ hb₁))
  have hlt : D < sampleK b*Real.exp (sampleL b)/(12*(c-b)) :=
    (lt_div_iff₀ (show 0 < 12*(c-b) by linarith)).mpr (by nlinarith)
  exact hlt.trans_le ((le_max_left _ _).trans (le_max_right _ _))

theorem sampled_table_rounding :
    ((594:ℝ) < sampleD (39/100) (79/200) ∧ sampleD (39/100) (79/200) ≤ 595) ∧
      ((212:ℝ) < sampleD (2/5) (33/80) ∧ sampleD (2/5) (33/80) ≤ 213) ∧
      ((143:ℝ) < sampleD (21/50) (87/200) ∧ sampleD (21/50) (87/200) ≤ 144) ∧
      ((100:ℝ) < sampleD (11/25) (183/400) ∧ sampleD (11/25) (183/400) ≤ 101) := by
  refine ⟨⟨?_,sampled_table_row1⟩,⟨?_,sampled_table_row2⟩,
    ⟨?_,sampled_table_row3⟩,⟨?_,sampled_table_row4⟩⟩
  · apply sampleD_lower_certificate (L:=10013/5000) (K:=12041/2500) (E:=926/125) <;>
      try norm_num [sampleK]
    · apply sampleL_lower_by_square <;> norm_num
    · apply exponential_lower_by_series <;> norm_num [Finset.sum_range_succ,Nat.factorial]
  · apply sampleD_lower_certificate (L:=4841/2500) (K:=23/5) (E:=6933/1000) <;>
      try norm_num [sampleK]
    · apply sampleL_lower_by_square <;> norm_num
    · apply exponential_lower_by_series <;> norm_num [Finset.sum_range_succ,Nat.factorial]
  · apply sampleD_lower_certificate (L:=4533/2500) (K:=21019/5000) (E:=613/100) <;>
      try norm_num [sampleK]
    · apply sampleL_lower_by_square <;> norm_num
    · apply exponential_lower_by_series <;> norm_num [Finset.sum_range_succ,Nat.factorial]
  · apply sampleD_lower_certificate (L:=17007/10000) (K:=38509/10000) (E:=5477/1000) <;>
      try norm_num [sampleK]
    · apply sampleL_lower_by_square <;> norm_num
    · apply exponential_lower_by_series <;> norm_num [Finset.sum_range_succ,Nat.factorial]

theorem sampled_table_blocking {astar : ℝ}
    (hastar : astar ∈ Set.Icc 0 (1/2)) (hroot : thresholdQ astar=0) :
    (∀ d ≥ (595:ℝ), StripBlocked (2/5) (1/2) d) ∧
      (∀ d ≥ (213:ℝ), StripBlocked (17/40) (1/2) d) ∧
      (∀ d ≥ (144:ℝ), StripBlocked (9/20) (1/2) d) ∧
      (∀ d ≥ (101:ℝ), StripBlocked (19/40) (1/2) d) := by
  have hrootUpper := (critical_root_bracket hastar hroot).2
  refine ⟨?_,?_,?_,?_⟩
  · intro d hd
    exact sampled_strip_blocking hastar hroot (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (sampled_table_row1.trans hd)
  · intro d hd
    exact sampled_strip_blocking hastar hroot (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (sampled_table_row2.trans hd)
  · intro d hd
    exact sampled_strip_blocking hastar hroot (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (sampled_table_row3.trans hd)
  · intro d hd
    exact sampled_strip_blocking hastar hroot (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (sampled_table_row4.trans hd)

end
end Pinning.Lattice
