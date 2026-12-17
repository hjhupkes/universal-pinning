import Pinning.SignedLineGeometry
import Pinning.StationaryObstruction

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def mergedJunction (W : Vertex → ℝ) : Vertex → ℝ :=
  starProfile (W .junction) (fun n => W (.site .incoming n))
    (fun n => max (W (.site .out₁ n)) (W (.site .out₂ n)))

def mergedLine (W : Vertex → ℝ) : ℤ → ℝ := signedProfile (mergedJunction W)

theorem ray_max_subsolution {a d l1 l2 u1 u2 r1 r2 : ℝ} (hd : 0 ≤ d)
    (h1 : 0 ≤ ray a d l1 u1 r1) (h2 : 0 ≤ ray a d l2 u2 r2) :
    0 ≤ ray a d (max l1 l2) (max u1 u2) (max r1 r2) := by
  rcases le_total u2 u1 with hu | hu
  · rw [max_eq_left hu]
    have hm := mul_nonneg hd (show 0 ≤ max l1 l2-l1+max r1 r2-r1 by
      linarith [le_max_left l1 l2,le_max_left r1 r2])
    dsimp [ray] at *
    linarith
  · rw [max_eq_right hu]
    have hm := mul_nonneg hd (show 0 ≤ max l1 l2-l2+max r1 r2-r2 by
      linarith [le_max_right l1 l2,le_max_right r1 r2])
    dsimp [ray] at *
    linarith

theorem merged_line_strict_range {a d : ℝ} {W : Vertex → ℝ}
    (hd : 0 < d) (hW : IsStationaryConnection a d W) :
    ∀ k, 0 < mergedLine W k ∧ mergedLine W k < 1 := by
  have hr := stationary_connection_strict hd hW.1 hW.2
  intro k
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact hr .junction
    | succ n => exact ⟨(hr (.site .out₁ n)).1.trans_le (le_max_left _ _),
        max_lt (hr (.site .out₁ n)).2 (hr (.site .out₂ n)).2⟩
  | negSucc n => exact hr (.site .incoming n)

theorem merged_line_off_hub_subsolution {a d : ℝ} {W : Vertex → ℝ}
    (hd : 0 ≤ d) (hs : ∀ x, residual a d W x=0) {k : ℤ} (hk : k ≠ 0) :
    0 ≤ lineResidual a d (mergedLine W) k := by
  have hin (n : ℕ) : residual a d (mergedJunction W) (.site .incoming n)=0 := by
    cases n with
    | zero => exact hs (.site .incoming 0)
    | succ n => exact hs (.site .incoming (n+1))
  have hout (n : ℕ) : 0 ≤ residual a d (mergedJunction W) (.site .out₁ n) := by
    cases n with
    | zero =>
      have h := ray_max_subsolution hd (hs (.site .out₁ 0)).ge (hs (.site .out₂ 0)).ge
      simpa only [residual,mergedJunction,starProfile,max_self] using h
    | succ n => exact ray_max_subsolution hd (hs (.site .out₁ (n+1))).ge (hs (.site .out₂ (n+1))).ge
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hk rfl)
    | succ n => exact (signed_positive_residual a d (mergedJunction W) n).symm ▸ hout n
  | negSucc n =>
    rw [show (Int.negSucc n:ℤ)= -((n+1:ℕ):ℤ) by omega]
    change 0 ≤ lineResidual a d (signedProfile (mergedJunction W)) (-((n+1:ℕ):ℤ))
    rw [signed_negative_residual,hin]

theorem merged_line_hub_residual {a d : ℝ} {W : Vertex → ℝ}
    (hs : residual a d W .junction=0) :
    lineResidual a d (mergedLine W) 0=
      d*(W .junction-min (W (.site .out₁ 0)) (W (.site .out₂ 0))) := by
  change ray a d (W (.site .incoming 0)) (W .junction)
    (max (W (.site .out₁ 0)) (W (.site .out₂ 0)))=_
  dsimp [residual,hub,ray] at *
  rcases le_total (W (.site .out₁ 0)) (W (.site .out₂ 0)) with h | h
  · rw [max_eq_right h,min_eq_left h]
    nlinarith
  · rw [max_eq_left h,min_eq_right h]
    nlinarith

theorem merged_line_right_limit {a d : ℝ} {W : Vertex → ℝ}
    (hd : 0 < d) (hW : IsStationaryConnection a d W) :
    Filter.Tendsto (mergedLine W) Filter.atTop (nhds 0) := by
  have hr := merged_line_strict_range hd hW
  have hl : Filter.Tendsto (fun n => max (W (.site .out₁ n)) (W (.site .out₂ n)))
      Filter.atTop (nhds 0) := by
    simpa only [max_self] using hW.2.2.2.2.1.max hW.2.2.2.2.2
  apply tendsto_order.2
  constructor
  · intro r hr0
    exact Filter.Eventually.of_forall (fun k => hr0.trans (hr k).1)
  · intro r hr0
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hl.eventually (eventually_lt_nhds hr0))
    refine Filter.eventually_atTop.mpr ⟨((N+1:ℕ):ℤ),fun k hk => ?_⟩
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, k=((n+1:ℕ):ℤ) := ⟨(k-1).toNat,by omega⟩
    exact hN n (by omega)

theorem merged_line_left_limit {a d : ℝ} {W : Vertex → ℝ}
    (hd : 0 < d) (hW : IsStationaryConnection a d W) :
    Filter.Tendsto (mergedLine W) Filter.atBot (nhds 1) := by
  have hr := merged_line_strict_range hd hW
  apply tendsto_order.2
  constructor
  · intro r hr1
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hW.2.2.2.1.eventually (eventually_gt_nhds hr1))
    refine Filter.eventually_atBot.mpr ⟨-((N+1:ℕ):ℤ),fun k hk => ?_⟩
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, k= -((n+1:ℕ):ℤ) := ⟨(-k-1).toNat,by omega⟩
    exact hN n (by omega)
  · intro r hr1
    exact Filter.Eventually.of_forall (fun k => (hr k).2.trans hr1)

end
end Pinning.Lattice
