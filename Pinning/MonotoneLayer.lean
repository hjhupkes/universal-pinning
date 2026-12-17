import Pinning.PrefixEnvelope
import Pinning.HalflineRelaxation

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def halflineIter (beta d : ℝ) (S : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => S
  | k+1 => halflineRelax beta d (halflineIter beta d S k)

theorem halfline_iter_bounds {beta d : ℝ} {S : ℕ → ℝ}
    (hb : 0 ≤ beta ∧ beta ≤ 1) (hd : 0 ≤ d)
    (hr : ∀ n, 0 ≤ S n ∧ S n ≤ 1) :
    ∀ k n, 0 ≤ halflineIter beta d S k n ∧ halflineIter beta d S k n ≤ 1 := by
  intro k
  induction k with
  | zero => exact hr
  | succ k ih => exact halfline_relax_bounds hb hd ih

theorem halfline_iter_spatial_order {beta d : ℝ} {S : ℕ → ℝ}
    (hb : 0 ≤ beta ∧ beta ≤ 1) (hd : 0 ≤ d)
    (hr : ∀ n, 0 ≤ S n ∧ S n ≤ 1) (hm : Monotone S) :
    ∀ k, Monotone (halflineIter beta d S k) := by
  intro k
  induction k with
  | zero => exact hm
  | succ k ih => exact halfline_relax_spatial_monotone hb hd (halfline_iter_bounds hb hd hr k) ih

theorem halfline_iter_time_order {beta d : ℝ} {S : ℕ → ℝ}
    (hb : 0 ≤ beta ∧ beta ≤ 1) (hd : 0 ≤ d)
    (hr : ∀ n, 0 ≤ S n ∧ S n ≤ 1) (hz : S 0=0)
    (hs : ∀ n, 0 ≤ ray beta d (S n) (S (n+1)) (S (n+2))) :
    ∀ k n, halflineIter beta d S k n ≤ halflineIter beta d S (k+1) n := by
  intro k
  induction k with
  | zero => exact halfline_subsolution_below_relax hd hz hs
  | succ k ih =>
    exact halfline_relax_order hb hd
      (halfline_iter_bounds hb hd hr k) (halfline_iter_bounds hb hd hr (k+1)) ih

/-- A monotone half-line subsolution with limit one admits a monotone
    stationary majorant. No evolution existence or rearrangement premise is assumed. -/
theorem monotone_halfline_stationary_majorant {beta d : ℝ} {S : ℕ → ℝ}
    (hb : 0 ≤ beta ∧ beta ≤ 1) (hd : 0 ≤ d)
    (hr : ∀ n, 0 ≤ S n ∧ S n ≤ 1) (hz : S 0=0) (hm : Monotone S)
    (hs : ∀ n, 0 ≤ ray beta d (S n) (S (n+1)) (S (n+2)))
    (hlim : Filter.Tendsto S Filter.atTop (nhds 1)) :
    ∃ W : ℕ → ℝ, W 0=0 ∧ (∀ n, 0 ≤ W n ∧ W n ≤ 1) ∧ Monotone W ∧
      (∀ n, S n ≤ W n) ∧
      (∀ n, ray beta d (W n) (W (n+1)) (W (n+2))=0) ∧
      Filter.Tendsto W Filter.atTop (nhds 1) := by
  let Y := halflineIter beta d S
  have hYr : ∀ k n, 0 ≤ Y k n ∧ Y k n ≤ 1 := halfline_iter_bounds hb hd hr
  have hYm : ∀ n, Monotone (fun k => Y k n) :=
    fun n => monotone_nat_of_le_succ (fun k => halfline_iter_time_order hb hd hr hz hs k n)
  have hYs : ∀ k, Monotone (Y k) := halfline_iter_spatial_order hb hd hr hm
  have hYz : ∀ k, Y k 0=0 := by
    intro k; cases k with
    | zero => exact hz
    | succ k => rfl
  have hbdd (n : ℕ) : BddAbove (Set.range (fun k => Y k n)) :=
    ⟨1,by rintro _ ⟨k,rfl⟩; exact (hYr k n).2⟩
  let W : ℕ → ℝ := fun n => ⨆ k, Y k n
  have hconv : ∀ n, Filter.Tendsto (fun k => Y k n) Filter.atTop (nhds (W n)) :=
    fun n => tendsto_atTop_ciSup (hYm n) (hbdd n)
  have hWr (n : ℕ) : 0 ≤ W n ∧ W n ≤ 1 :=
    ⟨ge_of_tendsto (hconv n) (Filter.Eventually.of_forall (fun k => (hYr k n).1)),
      le_of_tendsto (hconv n) (Filter.Eventually.of_forall (fun k => (hYr k n).2))⟩
  have hWz : W 0=0 := by
    have he : Filter.Tendsto (fun _ : ℕ => (0:ℝ)) Filter.atTop (nhds (W 0)) := by
      simpa only [hYz] using hconv 0
    exact tendsto_nhds_unique he tendsto_const_nhds
  have hWs : Monotone W := by
    intro m n hmn
    exact le_of_tendsto_of_tendsto (hconv m) (hconv n)
      (Filter.Eventually.of_forall (fun k => hYs k hmn))
  have hSW (n : ℕ) : S n ≤ W n := le_ciSup (hbdd n) 0
  have hfixed : ∀ n, halflineRelax beta d W n=W n := by
    intro n
    have hl := halfline_relax_tendsto (beta:=beta) (d:=d) hconv n
    have hr' := (hconv n).comp (Filter.tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hl hr'
  have hstat (n : ℕ) : ray beta d (W n) (W (n+1)) (W (n+2))=0 := by
    have h := hfixed (n+1)
    change (d*(W n+W (n+2))+W (n+1)+f beta (W (n+1)))/(2*d+1)=W (n+1) at h
    have he := (div_eq_iff (show 2*d+1≠0 by linarith)).mp h
    dsimp [ray]
    nlinarith
  refine ⟨W,hWz,hWr,hWs,hSW,hstat,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (Filter.Eventually.of_forall hSW) (Filter.Eventually.of_forall (fun n => (hWr n).2))

/-- Entire monotone-layer lemma: existence, boundary, strict range, all
    stationary equations, spatial order, limit one and the original deficit. -/
theorem discrete_monotone_halfline_layer {beta d : ℝ}
    (hb0 : 0 < beta) (hbhalf : beta < 1/2) (hd : 0 < d) :
    ∃ W : ℕ → ℝ, W 0=0 ∧ (∀ n, 0 < W (n+1) ∧ W (n+1) < 1) ∧
      Monotone W ∧ (∀ n, ray beta d (W n) (W (n+1)) (W (n+2))=0) ∧
      Filter.Tendsto W Filter.atTop (nhds 1) ∧
      (∀ n, rho (1-beta) d^n ≤ 1-W n) := by
  obtain ⟨Z,hz,hstrict,hstat,hlim,_⟩ := discrete_halfline_layer hb0 hbhalf hd
  have hZr : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1 := by
    intro n; cases n with
    | zero => simp [hz]
    | succ n => exact ⟨(hstrict n).1.le,(hstrict n).2.le⟩
  have hSr := prefix_envelope_bounds hZr
  have hSsub := prefix_envelope_subsolution hd.le hz (fun n => (hstrict n).1) hstat
  have hSlim : Filter.Tendsto (prefixEnvelope Z) Filter.atTop (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
      (Filter.Eventually.of_forall (prefix_envelope_ge Z))
      (Filter.Eventually.of_forall (fun n => (hSr n).2))
  obtain ⟨W,hWz,hWr,hWm,_,hWs,hWlim⟩ := monotone_halfline_stationary_majorant
    ⟨hb0.le,by linarith⟩ hd.le hSr hz (prefix_envelope_monotone Z) hSsub hSlim
  have hcontacts (n : ℕ) :
      (W (n+1)=0 → W n=0 ∧ W (n+2)=0) ∧
      (W (n+1)=1 → W n=1 ∧ W (n+2)=1) := by
    constructor
    · intro he
      have h := hWs n
      simp only [ray,he,f,zero_mul,mul_zero,sub_zero] at h
      constructor <;> nlinarith [(hWr n).1,(hWr (n+2)).1]
    · intro he
      have h := hWs n
      simp only [ray,he,f,sub_self,mul_zero,zero_mul] at h
      constructor <;> nlinarith [(hWr n).2,(hWr (n+2)).2]
  have hWstrict := halfline_strict_range hWz hWr hWlim
    (fun n => (hcontacts n).1) (fun n => (hcontacts n).2)
  exact ⟨W,hWz,hWstrict,hWm,hWs,hWlim,
    halfline_layer_deficit hb0.le hbhalf hd hWz hWr hWs hWlim⟩

theorem halfline_zero_extension_monotone {W : ℕ → ℝ} (hm : Monotone W) :
    Monotone (fun k : ℤ => W k.toNat) := fun _ _ h => hm (Int.toNat_le_toNat h)

theorem halfline_zero_extension_nonpositive {W : ℕ → ℝ} (hz : W 0=0)
    {k : ℤ} (hk : k ≤ 0) : W k.toNat=0 := by
  rw [Int.toNat_eq_zero.mpr hk,hz]

end
end Pinning.Lattice
