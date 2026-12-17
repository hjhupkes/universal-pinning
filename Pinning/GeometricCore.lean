import Pinning.CoreBarrier

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem high_geometric_reserve {a d t q margin : ℝ}
    (ha : a ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hm : 0 ≤ margin)
    (hmu : 1-a+margin ≤ d*(t+t⁻¹-2)) :
    ray a d (high (q/t)) (high q) (high (t*q)) ≤ -margin*weight (high q) := by
  have hid : ray a d (high (q/t)) (high q) (high (t*q)) =
      q*((1-q)*(1-q-a)-d*(t+t⁻¹-2)) := by
    unfold ray high f
    simp only [div_eq_mul_inv]
    ring
  have hp := mul_nonneg hq₀ (show 0 ≤ 2-a-q by linarith)
  have hprod := mul_nonneg hq₀ (show 0 ≤ d*(t+t⁻¹-2)-(1-a+margin) by linarith)
  have hsq := mul_nonneg hm (sq_nonneg q)
  rw [hid]
  dsimp [weight,high]
  nlinarith

theorem low_geometric_reserve {a d r q B margin : ℝ}
    (ha : 0 ≤ a) (hq₀ : 0 ≤ q) (hqB : q ≤ B) (hm : 0 ≤ margin)
    (hmu : d*(r+r⁻¹-2)+(1+a)*B+margin ≤ a) :
    ray a d (q/r) q (r*q) ≤ -margin*weight q := by
  have hid : ray a d (q/r) q (r*q) = q*(d*(r+r⁻¹-2)-a+(1+a)*q-q^2) := by
    unfold ray f
    simp only [div_eq_mul_inv]
    ring
  have hp := mul_nonneg (mul_nonneg hq₀ (show 0 ≤ 1+a by linarith))
    (sub_nonneg.mpr hqB)
  have hprod := mul_nonneg hq₀
    (show 0 ≤ a-(d*(r+r⁻¹-2)+(1+a)*B+margin) by linarith)
  have hc := pow_nonneg hq₀ 3
  have hs := mul_nonneg hm (sq_nonneg q)
  rw [hid]
  dsimp [weight]
  nlinarith

theorem high_geometric_tail_reserve {a d t v margin : ℝ}
    (ha : a ≤ 1) (ht₀ : 0 < t) (ht₁ : t < 1) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1)
    (hm : 0 ≤ margin) (hmu : 1-a+margin ≤ d*(t+t⁻¹-2)) (n : ℕ) :
    ray a d (high (v*t^n)) (high (v*t^(n+1))) (high (v*t^(n+2))) ≤
      -margin*weight (high (v*t^(n+1))) := by
  have hq₀ : 0 ≤ v*t^(n+1) := mul_nonneg hv₀ (pow_nonneg ht₀.le _)
  have hq₁ : v*t^(n+1) ≤ 1 := (mul_le_of_le_one_right hv₀
    (pow_le_one₀ ht₀.le ht₁.le)).trans hv₁
  have h := high_geometric_reserve ha hq₀ hq₁ hm hmu
  have hleft : v*t^(n+1)/t=v*t^n := by rw [pow_succ]; field_simp
  have hright : t*(v*t^(n+1))=v*t^(n+2) := by rw [show n+2=(n+1)+1 by omega,pow_succ]; ring
  simpa only [hleft,hright] using h

theorem low_geometric_tail_reserve {a d r w margin : ℝ}
    (ha : 0 ≤ a) (hr₀ : 0 < r) (hr₁ : r < 1) (hw : 0 ≤ w) (hm : 0 ≤ margin)
    (hmu : d*(r+r⁻¹-2)+(1+a)*w+margin ≤ a) (n : ℕ) :
    ray a d (w*r^n) (w*r^(n+1)) (w*r^(n+2)) ≤ -margin*weight (w*r^(n+1)) := by
  have hq₀ : 0 ≤ w*r^(n+1) := mul_nonneg hw (pow_nonneg hr₀.le _)
  have hq₁ : w*r^(n+1) ≤ w := mul_le_of_le_one_right hw (pow_le_one₀ hr₀.le hr₁.le)
  have h := low_geometric_reserve ha hq₀ hq₁ hm hmu
  have hleft : w*r^(n+1)/r=w*r^n := by rw [pow_succ]; field_simp
  have hright : r*(w*r^(n+1))=w*r^(n+2) := by rw [show n+2=(n+1)+1 by omega,pow_succ]; ring
  simpa only [hleft,hright] using h

theorem geometric_core_barrier {a d t r v w : ℝ} {U : Vertex → ℝ} {NI NO : ℕ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hr₀ : 0 < r) (hr₁ : r < 1) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1)
    (hmuI : 1-a ≤ d*(t+t⁻¹-2)) (hmuO : d*(r+r⁻¹-2)+(1+a)*w ≤ a)
    (hI : ∀ n, U (.site .incoming (NI+n))=high (v*t^n))
    (hO : ∀ n, U (.site .out₁ (NO+n))=w*r^n)
    (hsym : ∀ n, U (.site .out₂ n)=U (.site .out₁ n))
    (hz : 0 ≤ U .junction ∧ U .junction ≤ 1)
    (hIr : ∀ n, n<NI → 0 ≤ U (.site .incoming n) ∧ U (.site .incoming n) ≤ 1)
    (hOr : ∀ n, n<NO → 0 ≤ U (.site .out₁ n) ∧ U (.site .out₁ n) ≤ 1)
    (hh : residual a d U .junction ≤ 0)
    (hIc : ∀ n, n≤NI → residual a d U (.site .incoming n) ≤ 0)
    (hOc : ∀ n, n≤NO → residual a d U (.site .out₁ n) ≤ 0) :
    IsConnectionBarrier a d U := by
  have hIrange : ∀ n, 0 ≤ high (v*t^n) ∧ high (v*t^n) ≤ 1 := by
    intro n
    have hp := mul_nonneg hv₀ (pow_nonneg ht₀.le n)
    have hu : v*t^n ≤ 1 := (mul_le_of_le_one_right hv₀ (pow_le_one₀ ht₀.le ht₁.le)).trans hv₁
    dsimp [high]; constructor <;> linarith
  have hOrange : ∀ n, 0 ≤ w*r^n ∧ w*r^n ≤ 1 := by
    intro n
    exact ⟨mul_nonneg hw₀ (pow_nonneg hr₀.le n),
      (mul_le_of_le_one_right hw₀ (pow_le_one₀ hr₀.le hr₁.le)).trans hw₁⟩
  have hIall : ∀ n, residual a d U (.site .incoming n) ≤ 0 := by
    intro n
    by_cases hn : n≤NI
    · exact hIc n hn
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show NI+1≤n by omega)
      rw [show n=NI+k+1 by omega,exact_tail_residual hI]
      simpa only [zero_add,neg_zero,zero_mul] using
        high_geometric_tail_reserve ha₁ ht₀ ht₁ hv₀ hv₁ (margin:=0) le_rfl (by simpa using hmuI) k
  have hOall : ∀ n, residual a d U (.site .out₁ n) ≤ 0 := by
    intro n
    by_cases hn : n≤NO
    · exact hOc n hn
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show NO+1≤n by omega)
      rw [show n=NO+k+1 by omega,exact_tail_residual hO]
      simpa only [add_zero,neg_zero,zero_mul] using
        low_geometric_tail_reserve ha₀ hr₀ hr₁ hw₀ (margin:=0) le_rfl (by simpa using hmuO) k
  have hIrall := prefix_tail_range hIr hI hIrange
  have hOrall := prefix_tail_range hOr hO hOrange
  have hIlim := limit_of_exact_tail (U:=fun n => U (.site .incoming n))
    hI (high_tail_limit (v:=v) ht₀.le ht₁)
  have hOlim := limit_of_exact_tail (U:=fun n => U (.site .out₁ n)) hO
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁).const_mul w)
  refine ⟨?_,?_,hIlim,hOlim,?_⟩
  · intro x
    cases x with
    | junction => exact hh
    | site j n =>
      cases j with
      | incoming => exact hIall n
      | out₁ => exact hOall n
      | out₂ =>
        cases n with
        | zero => simpa only [residual,hsym] using hOall 0
        | succ n => simpa only [residual,hsym] using hOall (n+1)
  · intro x
    cases x with
    | junction => exact hz
    | site j n =>
      cases j with
      | incoming => exact hIrall n
      | out₁ => exact hOrall n
      | out₂ => simpa only [hsym] using hOrall n
  · simpa only [hsym] using hOlim

end
end Pinning.Lattice
