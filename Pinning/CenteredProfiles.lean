import Pinning.CrossingProfiles

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def centeredLine (v : ℤ → ℝ) (center k : ℤ) : ℝ := v (k+center)

theorem centered_line_residual (a d : ℝ) (v : ℤ → ℝ) (center k : ℤ) :
    lineResidual a d (centeredLine v center) k=lineResidual a d v (k+center) := by
  have h1 : (k-1)+center=(k+center)-1 := by omega
  have h2 : (k+1)+center=(k+center)+1 := by omega
  simp only [lineResidual,centeredLine,h1,h2]

theorem stationary_signed_off_hub {a d : ℝ} {U : Vertex → ℝ}
    (hs : ∀ x, residual a d U x=0) {k : ℤ} (hk : k ≠ 0) :
    lineResidual a d (signedProfile U) k=0 := by
  cases k with
  | ofNat n => cases n with
    | zero => exact False.elim (hk rfl)
    | succ n => exact (signed_positive_residual a d U n).trans (hs _)
  | negSucc n => exact (signed_negative_residual a d U n).trans (hs _)

theorem escaping_center_limit_stationary {A : ℕ → ℝ} {a d : ℝ}
    {U : ℕ → Vertex → ℝ} {centers : ℕ → ℤ} {v : ℤ → ℝ}
    (ha : Filter.Tendsto A Filter.atTop (nhds a))
    (hs : ∀ m x, residual (A m) d (U m) x=0)
    (he : ∀ k : ℤ, ∀ᶠ m in Filter.atTop, k+centers m ≠ 0)
    (hl : ∀ k, Filter.Tendsto (fun m => centeredLine (signedProfile (U m)) (centers m) k)
      Filter.atTop (nhds (v k))) :
    ∀ k, lineResidual a d v k=0 := by
  apply lattice_parameter_limit_stationary ha hl
  intro k
  filter_upwards [he k] with m hm
  rw [centered_line_residual]
  exact stationary_signed_off_hub (hs m) hm

theorem constant_junction_from_line {v : ℤ → ℝ}
    (hc : ∀ x, junctionFromLine v x=junctionFromLine v .junction) : ∀ k, v k=v 0 := by
  intro k
  cases k with
  | ofNat n => cases n with
    | zero => rfl
    | succ n => exact hc (.site .out₁ n)
  | negSucc n => exact hc (.site .incoming n)

theorem stationary_constant_value_root {a d : ℝ} {U : Vertex → ℝ}
    (hs : ∀ x, residual a d U x=0) (hc : ∀ x, U x=U .junction) : f a (U .junction)=0 := by
  have h := hs .junction
  simp only [residual,hub,hc] at h
  nlinarith

theorem crossing_height_nonroot {a : ℝ} (ha : 0 < a ∧ a < 1) : f a ((1+a)/2) ≠ 0 := by
  have h0 : 0 < (1+a)/2 := by linarith [ha.1]
  have h1 : 0 < 1-(1+a)/2 := by linarith [ha.2]
  have h2 : 0 < (1+a)/2-a := by linarith [ha.2]
  exact ne_of_gt (mul_pos (mul_pos h0 h1) h2)

end
end Pinning.Lattice
