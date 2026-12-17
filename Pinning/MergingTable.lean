import Pinning.MergingPropagation
import Pinning.SampledTable

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem sqrt_div_upper_square {x y U : ℝ} (hy : 0 < y) (hU : 0 ≤ U)
    (hs : x ≤ (y*U)^2) : Real.sqrt x/y ≤ U := by
  apply (div_le_iff₀ hy).mpr
  have h := Real.sqrt_le_iff.mpr ⟨mul_nonneg hy.le hU,hs⟩
  nlinarith

theorem sqrt_div_lower_square {x y L : ℝ} (hy : 0 < y) (_hL : 0 ≤ L)
    (hs : (y*L)^2 ≤ x) : L ≤ Real.sqrt x/y := by
  have hx : 0 ≤ x := (sq_nonneg _).trans hs
  have h := Real.sq_sqrt hx
  have hn := Real.sqrt_nonneg x
  apply (le_div_iff₀ hy).mpr
  nlinarith

theorem broad_M_enclosure_by_squares {b L U : ℝ} (hb : 0 < b) (hbhalf : b < 1/2)
    (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hlo : b^2*(1+(1-2*b)/(b^3*(2-b)))*L^2 ≤ 1-b)
    (hhi₁ : b ≤ ((1-b)*U)^2)
    (hhi₂ : 1-b ≤ b^2*(1+(1-2*b)/(b^3*(2-b)))*U^2) :
    L ≤ broadM b ∧ broadM b ≤ U := by
  have hR := scaleRatio_pos hb hbhalf
  have he := ratio_squared hb hbhalf
  constructor
  · apply le_trans (b:=Real.sqrt (1-b)/(b*scaleRatio b)) _ (le_max_right _ _)
    apply sqrt_div_lower_square (mul_pos hb hR) hL
    simpa only [mul_pow,he] using hlo
  · apply max_le
    · exact sqrt_div_upper_square (by linarith) hU hhi₁
    · apply sqrt_div_upper_square (mul_pos hb hR) hU
      simpa only [mul_pow,he] using hhi₂

theorem broad_m_lower_by_squares {b m : ℝ} (hb : 0 < b) (hbhalf : b < 1/2)
    (hm : 0 ≤ m) (hlo : m^2 ≤ b*(2-b)/6)
    (hhi : (1+(1-2*b)/(b^3*(2-b)))*m^2 ≤ (1-b^2)/6) : m ≤ broadm b := by
  apply le_min
  · have h := sqrt_div_lower_square (y:=(1:ℝ)) (by norm_num) hm (by simpa using hlo)
    simpa using h
  · apply sqrt_div_lower_square (scaleRatio_pos hb hbhalf) hm
    simpa only [mul_pow,ratio_squared hb hbhalf] using hhi

theorem broad_P_upper_by_squares {b P : ℝ} (hb : 0 < b) (hbhalf : b < 1/2)
    (hP : 0 ≤ P) (hlo : 6*b/(2-b) ≤ P^2)
    (hhi : 6*(1-b)/(1+b) ≤ (1+(1-2*b)/(b^3*(2-b)))*P^2) : broadP b ≤ P := by
  apply max_le
  · have h := sqrt_div_upper_square (y:=(1:ℝ)) (by norm_num) hP (by simpa using hlo)
    simpa using h
  · apply sqrt_div_upper_square (scaleRatio_pos hb hbhalf) hP
    simpa only [mul_pow,ratio_squared hb hbhalf] using hhi

theorem merging_D_upper_certificate {alpha b D L U m P K E EP : ℝ}
    (hb : 0 < b) (hbhalf : b < 1/2) (ha : 0 ≤ alpha) (hab : alpha < b)
    (hD : 1 ≤ D) (hL : 0 < L) (hMlo : L ≤ broadM b) (hMhi : broadM b ≤ U)
    (hm : 0 < m) (hmb : m ≤ broadm b) (hP : broadP b ≤ P)
    (hK : broadK b ≤ K) (hK₀ : 0 ≤ K) (hE : Real.exp U ≤ E)
    (hEP : Real.exp P ≤ EP)
    (hcore : K*E ≤ 3*(b-alpha)*D)
    (hhub : (3*P*EP/2+alpha/m+(b-alpha)/(4*L))^2 ≤ D) : mergingD alpha b ≤ D := by
  have hMpos := (broad_constants_pos hb hbhalf).1
  have hmpos := (broad_constants_pos hb hbhalf).2
  have hP₀ := broadP_nonneg b
  have hprod : broadK b*Real.exp (broadM b) ≤ K*E := by
    calc
      _ ≤ K*Real.exp (broadM b) := mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
      _ ≤ K*E := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hMhi).trans hE) hK₀
  have hflux : 3*broadP b*Real.exp (broadP b)/2 ≤ 3*P*EP/2 := by
    have hExp := (Real.exp_le_exp.mpr hP).trans hEP
    have hp₀ : 0 ≤ P := hP₀.trans hP
    gcongr
  have hreac : alpha/broadm b ≤ alpha/m := div_le_div_of_nonneg_left ha hm hmb
  have hspeed : broadSpeed alpha b ≤ (b-alpha)/(4*L) := by
    unfold broadSpeed
    exact div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by positivity)
      (mul_le_mul_of_nonneg_left hMlo (by norm_num))
  have hsum₀ : 0 ≤ 3*broadP b*Real.exp (broadP b)/2+alpha/broadm b+broadSpeed alpha b := by
    unfold broadSpeed
    positivity
  unfold mergingD
  refine max_le hD (max_le ?_ ?_)
  · apply (div_le_iff₀ (show 0 < 3*(b-alpha) by linarith)).mpr
    simpa only [mul_comm D] using hprod.trans hcore
  · exact (pow_le_pow_left₀ hsum₀ (by linarith [hflux,hreac,hspeed]) 2).trans hhub

theorem merging_D_lower_certificate {alpha b D L K E : ℝ} (hab : alpha < b)
    (hL : L ≤ broadM b) (hK : K ≤ broadK b) (hK₀ : 0 ≤ K)
    (hE : E ≤ Real.exp L) (_hE₀ : 0 ≤ E)
    (hcore : 3*(b-alpha)*D < K*E) : D < mergingD alpha b := by
  have hprod : K*E ≤ broadK b*Real.exp (broadM b) := by
    calc
      _ ≤ K*Real.exp (broadM b) := mul_le_mul_of_nonneg_left
        (hE.trans (Real.exp_le_exp.mpr hL)) hK₀
      _ ≤ broadK b*Real.exp (broadM b) := mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
  have hlt : D < broadK b*Real.exp (broadM b)/(3*(b-alpha)) :=
    (lt_div_iff₀ (show 0 < 3*(b-alpha) by linarith)).mpr (by
      simpa only [mul_comm D] using hcore.trans_le hprod)
  exact hlt.trans_le ((le_max_left _ _).trans (le_max_right _ _))


theorem merging_table_row1 :
    (121:ℝ) < mergingD (17/40) (9/20) ∧ mergingD (17/40) (9/20) ≤ 122 := by
  have hM := broad_M_enclosure_by_squares (b:=(9/20:ℝ))
    (L:=1261029/1000000) (U:=1261030/1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hK : (2574294/1000000:ℝ) ≤ broadK (9/20) ∧
      broadK (9/20) ≤ 2574295/1000000 := by
    rw [broadK,broadH,ratio_squared (by norm_num) (by norm_num)]
    norm_num
  constructor
  · apply merging_D_lower_certificate (L:=1261029/1000000)
      (K:=2574294/1000000) (E:=3529051/1000000) (hL:=hM.1) (hK:=hK.1) <;> try norm_num
    apply exponential_lower_by_series <;> norm_num [Finset.sum_range_succ,Nat.factorial]
  · apply merging_D_upper_certificate (L:=1261029/1000000) (U:=1261030/1000000)
      (m:=1/4) (P:=4/3) (K:=2574295/1000000) (E:=3529055/1000000) (EP:=4)
      (hMlo:=hM.1) (hMhi:=hM.2) (hK:=hK.2) <;> try norm_num
    · apply broad_m_lower_by_squares <;> norm_num
    · apply broad_P_upper_by_squares <;> norm_num
    · apply exponential_upper_by_quarter <;>
        norm_num [quarterExpUpper,Finset.sum_range_succ,Nat.factorial]
    · apply exponential_upper_by_quarter <;>
        norm_num [quarterExpUpper,Finset.sum_range_succ,Nat.factorial]

theorem merging_table_row2 :
    (341:ℝ) < mergingD (23/50) (47/100) ∧ mergingD (23/50) (47/100) ≤ 342 := by
  have hM := broad_M_enclosure_by_squares (b:=(47/100:ℝ))
    (L:=1319654/1000000) (U:=1319655/1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hK : (2735217/1000000:ℝ) ≤ broadK (47/100) ∧
      broadK (47/100) ≤ 2735218/1000000 := by
    rw [broadK,broadH,ratio_squared (by norm_num) (by norm_num)]
    norm_num
  constructor
  · apply merging_D_lower_certificate (L:=1319654/1000000)
      (K:=2735217/1000000) (E:=3742126/1000000) (hL:=hM.1) (hK:=hK.1) <;> try norm_num
    apply exponential_lower_by_series <;> norm_num [Finset.sum_range_succ,Nat.factorial]
  · apply merging_D_upper_certificate (L:=1319654/1000000) (U:=1319655/1000000)
      (m:=1/4) (P:=3/2) (K:=2735218/1000000) (E:=3742131/1000000) (EP:=5)
      (hMlo:=hM.1) (hMhi:=hM.2) (hK:=hK.2) <;> try norm_num
    · apply broad_m_lower_by_squares <;> norm_num
    · apply broad_P_upper_by_squares <;> norm_num
    · apply exponential_upper_by_quarter <;>
        norm_num [quarterExpUpper,Finset.sum_range_succ,Nat.factorial]
    · apply exponential_upper_by_quarter <;>
        norm_num [quarterExpUpper,Finset.sum_range_succ,Nat.factorial]

theorem merging_table_row3 :
    (772:ℝ) < mergingD (97/200) (49/100) ∧ mergingD (97/200) (49/100) ≤ 773 := by
  have hM := broad_M_enclosure_by_squares (b:=(49/100:ℝ))
    (L:=1381730/1000000) (U:=1381731/1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hK : (2908414/1000000:ℝ) ≤ broadK (49/100) ∧
      broadK (49/100) ≤ 2908415/1000000 := by
    rw [broadK,broadH,ratio_squared (by norm_num) (by norm_num)]
    norm_num
  constructor
  · apply merging_D_lower_certificate (L:=1381730/1000000)
      (K:=2908414/1000000) (E:=3981784/1000000) (hL:=hM.1) (hK:=hK.1) <;> try norm_num
    apply exponential_lower_by_series <;> norm_num [Finset.sum_range_succ,Nat.factorial]
  · apply merging_D_upper_certificate (L:=1381730/1000000) (U:=1381731/1000000)
      (m:=1/4) (P:=3/2) (K:=2908415/1000000) (E:=3981789/1000000) (EP:=5)
      (hMlo:=hM.1) (hMhi:=hM.2) (hK:=hK.2) <;> try norm_num
    · apply broad_m_lower_by_squares <;> norm_num
    · apply broad_P_upper_by_squares <;> norm_num
    · apply exponential_upper_by_quarter <;>
        norm_num [quarterExpUpper,Finset.sum_range_succ,Nat.factorial]
    · apply exponential_upper_by_quarter <;>
        norm_num [quarterExpUpper,Finset.sum_range_succ,Nat.factorial]

theorem merging_table_row4 :
    (1593:ℝ) < mergingD (197/400) (99/200) ∧ mergingD (197/400) (99/200) ≤ 1594 := by
  have hM := broad_M_enclosure_by_squares (b:=(99/200:ℝ))
    (L:=1397844/1000000) (U:=1397845/1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hK : (2953773/1000000:ℝ) ≤ broadK (99/200) ∧
      broadK (99/200) ≤ 2953774/1000000 := by
    rw [broadK,broadH,ratio_squared (by norm_num) (by norm_num)]
    norm_num
  constructor
  · apply merging_D_lower_certificate (L:=1397844/1000000)
      (K:=2953773/1000000) (E:=4046466/1000000) (hL:=hM.1) (hK:=hK.1) <;> try norm_num
    apply exponential_lower_by_series <;> norm_num [Finset.sum_range_succ,Nat.factorial]
  · apply merging_D_upper_certificate (L:=1397844/1000000) (U:=1397845/1000000)
      (m:=1/4) (P:=3/2) (K:=2953774/1000000) (E:=4046471/1000000) (EP:=5)
      (hMlo:=hM.1) (hMhi:=hM.2) (hK:=hK.2) <;> try norm_num
    · apply broad_m_lower_by_squares <;> norm_num
    · apply broad_P_upper_by_squares <;> norm_num
    · apply exponential_upper_by_quarter <;>
        norm_num [quarterExpUpper,Finset.sum_range_succ,Nat.factorial]
    · apply exponential_upper_by_quarter <;>
        norm_num [quarterExpUpper,Finset.sum_range_succ,Nat.factorial]

theorem merging_table_propagation :
    (∀ d ≥ (122:ℝ), ∀ a ∈ Set.Ico (3/5) 1, ∀ N1 N2 : ℕ, LeftInvasion a d N1 N2) ∧
    (∀ d ≥ (342:ℝ), ∀ a ∈ Set.Ico (11/20) 1, ∀ N1 N2 : ℕ, LeftInvasion a d N1 N2) ∧
    (∀ d ≥ (773:ℝ), ∀ a ∈ Set.Ico (13/25) 1, ∀ N1 N2 : ℕ, LeftInvasion a d N1 N2) ∧
    (∀ d ≥ (1594:ℝ), ∀ a ∈ Set.Ico (51/100) 1, ∀ N1 N2 : ℕ, LeftInvasion a d N1 N2) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro d hd a ha N1 N2
    exact merging_left_invasion (by linarith [ha.2]) (by linarith [ha.1])
      (by norm_num : (17/40:ℝ) < 9/20) (by norm_num)
      (merging_table_row1.2.trans hd) N1 N2
  · intro d hd a ha N1 N2
    exact merging_left_invasion (by linarith [ha.2]) (by linarith [ha.1])
      (by norm_num : (23/50:ℝ) < 47/100) (by norm_num)
      (merging_table_row2.2.trans hd) N1 N2
  · intro d hd a ha N1 N2
    exact merging_left_invasion (by linarith [ha.2]) (by linarith [ha.1])
      (by norm_num : (97/200:ℝ) < 49/100) (by norm_num)
      (merging_table_row3.2.trans hd) N1 N2
  · intro d hd a ha N1 N2
    exact merging_left_invasion (by linarith [ha.2]) (by linarith [ha.1])
      (by norm_num : (197/400:ℝ) < 99/200) (by norm_num)
      (merging_table_row4.2.trans hd) N1 N2

end
end Pinning.Lattice
