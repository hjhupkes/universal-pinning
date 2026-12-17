import Pinning.Graph
import Pinning.Spectral

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def high (q : ℝ) := 1-q
def low (C q : ℝ) := q-C*q^2
def tailP (a C q : ℝ) := (1-C*q)^3+(1+a)*C*(2-C*q)
def tailC (a d : ℝ) := (1+a)/(a*(3+a/d))

theorem tailC_pos {a d : ℝ} (ha : 0 < a) (hd : 0 < d) : 0 < tailC a d := by
  unfold tailC
  positivity

theorem tailC_cancellation {a d r : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hr : r ≠ 0) (hrec : d*(r+r⁻¹-2)=a) :
    tailC a d * (d*(r^2+r⁻¹^2-2)-a) = 1+a := by
  rw [second_characteristic (ne_of_gt hd) hr hrec]
  have hf : 4*a+a^2/d-a = a*(3+a/d) := by ring
  rw [hf]
  unfold tailC
  exact div_mul_cancel₀ (1+a) (ne_of_gt (by positivity : 0 < a*(3+a/d)))

theorem high_residual {a d t : ℝ} (hrec : d*(t+t⁻¹-2)=1-a) (q : ℝ) :
    ray a d (high (q/t)) (high q) (high (t*q)) = -q^2*(2-a-q) := by
  unfold ray high f
  linear_combination -q*hrec

theorem low_residual {a d r C : ℝ} (hrec : d*(r+r⁻¹-2)=a)
    (hC : C*(d*(r^2+r⁻¹^2-2)-a)=1+a) (q : ℝ) :
    ray a d (low C (q/r)) (low C q) (low C (r*q)) = -q^3*tailP a C q := by
  unfold ray low f tailP
  linear_combination q*hrec - q^2*hC

theorem tailP_positive {a C q : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hCq : C*q < 1) : 0 < tailP a C q := by
  unfold tailP
  have h₁ : 0 < (1-C*q)^3 := pow_pos (by linarith) _
  have h₂ : 0 < (1+a)*C*(2-C*q) :=
    mul_pos (mul_pos (by linarith) hC) (by linarith)
  linarith

theorem high_residual_negative {a d t q : ℝ} (ha : a < 1)
    (hrec : d*(t+t⁻¹-2)=1-a) (hq₀ : 0 < q) (hq₁ : q < 1) :
    ray a d (high (q/t)) (high q) (high (t*q)) < 0 := by
  rw [high_residual hrec]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hq₀)) (by linarith)

theorem low_residual_negative {a d r C q : ℝ} (ha : 0 < a) (hC₀ : 0 < C)
    (hrec : d*(r+r⁻¹-2)=a) (hC : C*(d*(r^2+r⁻¹^2-2)-a)=1+a)
    (hq : 0 < q) (hCq : C*q < 1) :
    ray a d (low C (q/r)) (low C q) (low C (r*q)) < 0 := by
  rw [low_residual hrec hC]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos hq 3)) (tailP_positive ha hC₀ hCq)

theorem incoming_matching {a d t z v : ℝ} (hd : 0 < d)
    (hrec : d*(t+t⁻¹-2)=1-a) :
    ray a d z (high v) (high (t*v)) ≤ 0 ↔
      z ≤ 1-v/t+v^2*(2-a-v)/d := by
  have h := high_residual hrec v
  have hdiv := div_mul_cancel₀ (v^2*(2-a-v)) (ne_of_gt hd)
  dsimp [ray, high] at *
  constructor <;> intro hz <;> nlinarith

theorem outgoing_matching {a d r C z w : ℝ} (hd : 0 < d)
    (hrec : d*(r+r⁻¹-2)=a) (hC : C*(d*(r^2+r⁻¹^2-2)-a)=1+a) :
    ray a d z (low C w) (low C (r*w)) ≤ 0 ↔
      z ≤ low C (w/r)+w^3*tailP a C w/d := by
  have h := low_residual hrec hC w
  have hdiv := div_mul_cancel₀ (w^3*tailP a C w) (ne_of_gt hd)
  dsimp [ray] at *
  constructor <;> intro hz <;> nlinarith

def cap (C : ℝ) := if C ≤ 1/4 then 2/(1+Real.sqrt (1-4*C)) else 1/C

theorem cap_small_spec {C : ℝ} (hC₀ : 0 < C) (hC₁ : C ≤ 1/4) :
    0 < cap C ∧ C*cap C ≤ 1/2 ∧ low C (cap C)=1 := by
  have hs₀ := Real.sqrt_nonneg (1-4*C)
  have hs2 := Real.sq_sqrt (show 0 ≤ 1-4*C by linarith)
  have hden : 0 < 1+Real.sqrt (1-4*C) := by linarith
  have hmul : C*(2/(1+Real.sqrt (1-4*C))) = (1-Real.sqrt (1-4*C))/2 := by
    field_simp [ne_of_gt hden]
    simp only [mul_comm C 4] at *
    nlinarith
  rw [cap, if_pos hC₁]
  refine ⟨div_pos (by norm_num) hden, ?_, ?_⟩
  · rw [hmul]; linarith
  · unfold low
    field_simp [ne_of_gt hden]
    nlinarith

theorem cap_admissible {C q : ℝ} (hC : 0 < C) (hq₀ : 0 < q) (hq : q < cap C) :
    0 < low C q ∧ low C q < 1 ∧ C*q < 1 := by
  by_cases hc : C ≤ 1/4
  · obtain ⟨hcappos, hhalf, hvalue⟩ := cap_small_spec hC hc
    have hCq : C*q < C*cap C := mul_lt_mul_of_pos_left hq hC
    have hsum : 0 < 1-C*(cap C+q) := by nlinarith
    have hprod := mul_pos (sub_pos.mpr hq) hsum
    have hlow := mul_pos hq₀ (show 0 < 1-C*q by linarith)
    dsimp [low] at *
    refine ⟨by nlinarith, by nlinarith, by linarith⟩
  · have hcap : cap C = 1/C := by unfold cap; rw [if_neg hc]
    rw [hcap, lt_div_iff₀ hC] at hq
    have hlow := mul_pos hq₀ (show 0 < 1-C*q by nlinarith)
    have hs := sq_nonneg (2*C*q-1)
    have hgap : 0 < 4*C-1 := by linarith
    dsimp [low]
    refine ⟨by nlinarith, ?_, by nlinarith⟩
    nlinarith

theorem high_tail_limit {t v : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    Filter.Tendsto (fun n : ℕ => high (v*t^n)) Filter.atTop (nhds 1) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one ht₀ ht₁).const_mul v
  simpa [high] using tendsto_const_nhds.sub h

theorem low_tail_limit {r w C : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Filter.Tendsto (fun n : ℕ => low C (w*r^n)) Filter.atTop (nhds 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).const_mul w
  simpa [low] using h.sub ((h.pow 2).const_mul C)

theorem high_geometric_stencil {a d t v : ℝ} (ha : a < 1)
    (ht₀ : 0 < t) (ht₁ : t < 1) (hv₀ : 0 < v) (hv₁ : v < 1)
    (hrec : d*(t+t⁻¹-2)=1-a) (n : ℕ) :
    ray a d (high (v*t^n)) (high (v*t^(n+1))) (high (v*t^(n+2))) < 0 := by
  have hpow : t^(n+1) ≤ 1 := pow_le_one₀ ht₀.le ht₁.le
  have hq : v*t^(n+1) < 1 := lt_of_le_of_lt
    (by nlinarith [mul_nonneg hv₀.le (sub_nonneg.mpr hpow)]) hv₁
  have h := high_residual_negative ha hrec (mul_pos hv₀ (pow_pos ht₀ _)) hq
  have hleft : v*t^(n+1)/t = v*t^n := by
    rw [pow_succ]
    field_simp [ne_of_gt ht₀]
  have hright : t*(v*t^(n+1)) = v*t^(n+2) := by rw [pow_succ]; ring
  simpa only [hleft, hright] using h

theorem low_geometric_stencil {a d r C w : ℝ} (ha : 0 < a)
    (hr₀ : 0 < r) (hr₁ : r < 1) (hC₀ : 0 < C)
    (hw₀ : 0 < w) (hw : w < cap C)
    (hrec : d*(r+r⁻¹-2)=a) (hC : C*(d*(r^2+r⁻¹^2-2)-a)=1+a) (n : ℕ) :
    ray a d (low C (w*r^n)) (low C (w*r^(n+1))) (low C (w*r^(n+2))) < 0 := by
  have hpow : r^(n+1) ≤ 1 := pow_le_one₀ hr₀.le hr₁.le
  have hqle : w*r^(n+1) ≤ w := by
    nlinarith [mul_nonneg hw₀.le (sub_nonneg.mpr hpow)]
  have hqpos := mul_pos hw₀ (pow_pos hr₀ (n+1))
  have hqcap := lt_of_le_of_lt hqle hw
  have hCq := (cap_admissible hC₀ hqpos hqcap).2.2
  have h := low_residual_negative ha hC₀ hrec hC hqpos hCq
  have hleft : w*r^(n+1)/r = w*r^n := by
    rw [pow_succ]
    field_simp [ne_of_gt hr₀]
  have hright : r*(w*r^(n+1)) = w*r^(n+2) := by rw [pow_succ]; ring
  simpa only [hleft, hright] using h

/-- The unlifted barrier assertion of the manuscript matching theorem, on all vertices. -/
theorem matching_barrier {a d z v w : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hd : 0 < d)
    (hz₀ : 0 < z) (hz₁ : z < 1) (hv₀ : 0 < v) (hv₁ : v < 1)
    (hw₀ : 0 < w) (hw : w < cap (tailC a d))
    (hh : hub a d (high v) (low (tailC a d) w) (low (tailC a d) w) z ≤ 0)
    (hi : ray a d z (high v) (high (rho (1-a) d*v)) ≤ 0)
    (ho : ray a d z (low (tailC a d) w) (low (tailC a d) (rho a d*w)) ≤ 0) :
    IsConnectionBarrier a d (starProfile z
      (fun n => high (v*rho (1-a) d^n))
      (fun n => low (tailC a d) (w*rho a d^n))) := by
  obtain ⟨hr₀, hr₁, hrrec⟩ := rho_spec ha₀ hd
  obtain ⟨ht₀, ht₁, htrec⟩ := rho_spec (show 0 < 1-a by linarith) hd
  have hC₀ := tailC_pos ha₀ hd
  have hC := tailC_cancellation ha₀ hd (ne_of_gt hr₀) hrrec
  refine ⟨star_supersolution ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hh
  · simpa [mul_comm] using hi
  · simpa [mul_comm] using ho
  · intro n; exact (high_geometric_stencil ha₁ ht₀ ht₁ hv₀ hv₁ htrec n).le
  · intro n; exact (low_geometric_stencil ha₀ hr₀ hr₁ hC₀ hw₀ hw hrrec hC n).le
  · apply star_range ⟨hz₀.le, hz₁.le⟩
    · intro n
      have hp : 0 < v*rho (1-a) d^n := mul_pos hv₀ (pow_pos ht₀ n)
      have hu : v*rho (1-a) d^n < 1 := lt_of_le_of_lt
        (by nlinarith [mul_nonneg hv₀.le (sub_nonneg.mpr
          (pow_le_one₀ ht₀.le ht₁.le : rho (1-a) d^n ≤ 1))]) hv₁
      dsimp [high]
      constructor <;> linarith
    · intro n
      have hp := mul_pos hw₀ (pow_pos hr₀ n)
      have hqle : w*rho a d^n ≤ w := by
        nlinarith [mul_nonneg hw₀.le (sub_nonneg.mpr
          (pow_le_one₀ hr₀.le hr₁.le : rho a d^n ≤ 1))]
      have hadm := cap_admissible hC₀ hp (lt_of_le_of_lt hqle hw)
      exact ⟨hadm.1.le, hadm.2.1.le⟩
  · exact high_tail_limit ht₀.le ht₁
  · exact low_tail_limit hr₀.le hr₁
  · exact low_tail_limit hr₀.le hr₁

end
end Pinning.Lattice
