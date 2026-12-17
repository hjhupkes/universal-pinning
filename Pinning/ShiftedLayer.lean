import Pinning.Layer
import Pinning.Core
import Pinning.Comparison

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def shiftLayer (N : ℕ) (Z : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n ≤ N then 0 else Z (n-N)

theorem shiftLayer_exact_tail {Z : ℕ → ℝ} (hzero : Z 0=0) (N k : ℕ) :
    shiftLayer N Z (N+k) = Z k := by
  cases k with
  | zero => simp [shiftLayer, hzero]
  | succ k => simp [shiftLayer, show ¬N+(k+1)≤N by omega]

/-- Moving the layer outward and filling the prefix with zero preserves every
    residual inequality, including the newly created interface and first graph site. -/
theorem shifted_layer_barrier {a beta d : ℝ} {Z : ℕ → ℝ}
    (hab : a ≤ beta) (hd : 0 ≤ d) (hzero : Z 0=0)
    (hrange : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1)
    (heq : ∀ n, ray beta d (Z n) (Z (n+1)) (Z (n+2))=0)
    (hlim : Filter.Tendsto Z Filter.atTop (nhds 1)) (N : ℕ) :
    let V := starProfile 0 (fun n => shiftLayer N Z (n+1)) (fun _ => 0)
    (∀ x, 0 ≤ residual a d V x) ∧ (∀ x, 0 ≤ V x ∧ V x ≤ 1) ∧
      Filter.Tendsto (fun n => V (.site .incoming n)) Filter.atTop (nhds 1) ∧
      (∀ n, V (.site .out₁ n)=0 ∧ V (.site .out₂ n)=0) := by
  dsimp only
  have hqr : ∀ n, 0 ≤ shiftLayer N Z n ∧ shiftLayer N Z n ≤ 1 := by
    intro n
    by_cases hn : n≤N
    · simp [shiftLayer, hn]
    · simpa only [shiftLayer, if_neg hn] using hrange (n-N)
  have hqzero : shiftLayer N Z 0=0 := by simp [shiftLayer]
  have hsite : ∀ n, 0 ≤ ray a d (Z n) (Z (n+1)) (Z (n+2)) := by
    intro n
    have hw := mul_nonneg (sub_nonneg.mpr hab)
      (weight_nonneg (hrange (n+1)).1 (hrange (n+1)).2)
    have hf := detuning a beta (Z (n+1))
    unfold ray at *
    linarith [heq n]
  have hshift : ∀ n, 0 ≤ ray a d (shiftLayer N Z n)
      (shiftLayer N Z (n+1)) (shiftLayer N Z (n+2)) := by
    intro n
    by_cases hn : n+1≤N
    · have hz : shiftLayer N Z (n+1)=0 := by simp [shiftLayer, hn]
      simpa [ray, f, hz] using mul_nonneg hd (add_nonneg (hqr n).1 (hqr (n+2)).1)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N≤n by omega)
      simpa only [Nat.add_assoc, shiftLayer_exact_tail hzero] using hsite k
  have hqrange := star_range (z := (0:ℝ)) (i := fun n => shiftLayer N Z (n+1))
    (o := fun _ => 0) (by norm_num) (fun n => hqr (n+1)) (by intro n; norm_num)
  have hqlim : Filter.Tendsto (shiftLayer N Z) Filter.atTop (nhds 1) :=
    limit_of_exact_tail (shiftLayer_exact_tail hzero N) hlim
  refine ⟨?_, hqrange, hqlim.comp (Filter.tendsto_add_atTop_nat 1), fun _ => ⟨rfl,rfl⟩⟩
  intro x
  cases x with
  | junction => simpa [residual, starProfile, hub, f] using mul_nonneg hd (hqr 1).1
  | site j n =>
    cases j <;> cases n with
    | zero => first | simpa [residual, starProfile, hqzero] using hshift 0
                    | simp [residual, starProfile, ray, f]
    | succ n => first | exact hshift (n+1)
                      | simp [residual, starProfile, ray, f]

/-- The entire-ray ordering argument of Section 7, with the upper tail estimate
    and the lower layer's deficit as explicit hypotheses. -/
theorem shifted_layer_below_upper {Z : ℕ → ℝ} {U : Vertex → ℝ} {C tau r : ℝ}
    (hzero : Z 0=0) (hU : ∀ x, 0 ≤ U x)
    (htau : 0 ≤ tau) (htr : tau ≤ r) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hupper : ∀ n, 1-U (.site .incoming n) ≤ C*tau^n)
    (hdeficit : ∀ n, r^n ≤ 1-Z n) :
    ∃ N : ℕ, ∀ x, starProfile 0 (fun n => shiftLayer N Z (n+1)) (fun _ => 0) x ≤ U x := by
  have ht₁ : tau < 1 := lt_of_le_of_lt htr hr₁
  have hlim : Filter.Tendsto (fun n : ℕ => C*tau^n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one htau ht₁).const_mul C
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (hlim.eventually (eventually_lt_nhds hr₀))
  refine ⟨N, fun x => ?_⟩
  cases x with
  | junction => exact hU _
  | site j n =>
    cases j with
    | out₁ => exact hU _
    | out₂ => exact hU _
    | incoming =>
      by_cases hn : n<N
      · simpa [starProfile, shiftLayer, show n+1≤N by omega] using hU (.site .incoming n)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
        have htail : shiftLayer N Z (N+k+1)=Z (k+1) := by
          simpa only [Nat.add_assoc] using shiftLayer_exact_tail hzero N (k+1)
        have hpow : tau^k ≤ r^k := pow_le_pow_left₀ htau htr k
        have hcoeff : C*tau^(N+k) ≤ r^(k+1) := by
          rw [pow_add, pow_succ]
          calc C*(tau^N*tau^k) = (C*tau^N)*tau^k := by ring
               _ ≤ r*tau^k := mul_le_mul_of_nonneg_right (hN N le_rfl).le (pow_nonneg htau k)
               _ ≤ r*r^k := mul_le_mul_of_nonneg_left hpow hr₀.le
               _ = r^k*r := mul_comm _ _
        change shiftLayer N Z (N+k+1) ≤ U (.site .incoming (N+k))
        rw [htail]
        linarith [hupper (N+k), hdeficit (k+1)]

/-- Existence and ordering of the lower junction barrier, using the constructed
    layer rather than assuming it. The upper graph barrier and its tail estimate
    are the remaining explicit inputs from the other blocking constructions. -/
theorem exists_ordered_junction_layer {a beta d C tau : ℝ} {U : Vertex → ℝ}
    (hb₀ : 0 < beta) (hb₁ : beta < 1/2) (hd : 0 < d) (hab : a ≤ beta)
    (hU : IsConnectionBarrier a d U) (htau : 0 ≤ tau)
    (htr : tau ≤ rho (1-beta) d)
    (hupper : ∀ n, 1-U (.site .incoming n) ≤ C*tau^n) :
    ∃ V : Vertex → ℝ, (∀ x, 0 ≤ residual a d V x) ∧
      (∀ x, 0 ≤ V x ∧ V x ≤ 1) ∧ (∀ x, V x ≤ U x) ∧
      Filter.Tendsto (fun n => V (.site .incoming n)) Filter.atTop (nhds 1) ∧
      (∀ n, V (.site .out₁ n)=0 ∧ V (.site .out₂ n)=0) := by
  obtain ⟨Z, hzero, hstrict, heq, hlim, hdeficit⟩ := discrete_halfline_layer hb₀ hb₁ hd
  have hrange : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1 := by
    intro n
    cases n with
    | zero => simp [hzero]
    | succ n => exact ⟨(hstrict n).1.le, (hstrict n).2.le⟩
  have hr := rho_spec (show 0 < 1-beta by linarith) hd
  obtain ⟨N, horder⟩ := shifted_layer_below_upper hzero (fun x => (hU.2.1 x).1)
    htau htr hr.1 hr.2.1 hupper hdeficit
  obtain ⟨hsub, hVr, hVI, hVO⟩ := shifted_layer_barrier hab hd.le hzero hrange heq hlim N
  exact ⟨_, hsub, hVr, horder, hVI, hVO⟩

end
end Pinning.Lattice
