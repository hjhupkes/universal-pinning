import Pinning.Graph
import Pinning.Spectral

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem low_reaction_control {a b u : ℝ} (hb : b ≤ 1) (hba : b ≤ a)
    (hu₀ : 0 ≤ u) (hu : u ≤ b) :
    (1-b)*(a-b)*u+f a u ≤ 0 := by
  have hprod : (1-b)*(a-b) ≤ (1-u)*(a-u) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h := mul_le_mul_of_nonneg_right hprod hu₀
  dsimp [f]
  nlinarith

theorem geometric_laplacian {mu d r : ℝ} (hr : r ≠ 0)
    (hrec : d*(r+r⁻¹-2)=mu) (b : ℝ) (n : ℕ) :
    d*(b*r^n-2*(b*r^(n+1))+b*r^(n+2)) = mu*(b*r^(n+1)) := by
  have hp := characteristic_polynomial hr hrec
  simp only [pow_succ]
  linear_combination b*r^n*hp

theorem small_hub {a d r : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hd : 0 < d) (hdsmall : d ≤ a^2/4) (hr : r ≤ 1) :
    hub a d 1 (a/2*r) (a/2*r) (a/2) ≤ 0 := by
  have h₁ := mul_nonneg (show 0 ≤ 1-a/2 by linarith)
    (show 0 ≤ a^2/4-d by linarith)
  have h₂ := mul_nonneg (show 0 ≤ d*a by positivity) (sub_nonneg.mpr hr)
  unfold hub f
  nlinarith

/-- All sites, [0,1] range, and both far-field limits for Proposition 4.1's upper barrier. -/
theorem small_diffusion_barrier {a d : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hd : 0 < d) (hdsmall : d ≤ a^2/4) :
    IsConnectionBarrier a d (starProfile (a/2) (fun _ => 1)
      (fun n => (a/2)*rho ((1-a/2)*(a-a/2)) d^(n+1))) := by
  let b := a/2
  let mu := (1-b)*(a-b)
  let r := rho mu d
  have hb₀ : 0 < b := by dsimp [b]; linarith
  have hb₁ : b < 1 := by dsimp [b]; linarith
  have hba : b ≤ a := by dsimp [b]; linarith
  have hmu : 0 < mu := mul_pos (by linarith) (by dsimp [b]; linarith)
  obtain ⟨hr₀, hr₁, hrec⟩ := rho_spec hmu hd
  have hr : 0 < r ∧ r < 1 := ⟨hr₀, hr₁⟩
  have hbound : ∀ n : ℕ, 0 < b*r^n ∧ b*r^n ≤ b := by
    intro n
    refine ⟨mul_pos hb₀ (pow_pos hr.1 n), ?_⟩
    have hpow : r^n ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
    nlinarith [mul_nonneg hb₀.le (sub_nonneg.mpr hpow)]
  have hray : ∀ n : ℕ, ray a d (b*r^n) (b*r^(n+1)) (b*r^(n+2)) ≤ 0 := by
    intro n
    unfold ray
    rw [geometric_laplacian (ne_of_gt hr.1) hrec]
    exact low_reaction_control hb₁.le hba (hbound (n+1)).1.le (hbound (n+1)).2
  change IsConnectionBarrier a d (starProfile b (fun _ => 1) (fun n => b*r^(n+1)))
  refine ⟨star_supersolution ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_⟩
  · simpa [b] using small_hub ha₀ ha₁ hd hdsmall hr.2.le
  · dsimp [ray, f]; nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hb₁.le)]
  · simpa using hray 0
  · intro n; norm_num [ray, f]
  · intro n; exact hray (n+1)
  · apply star_range ⟨hb₀.le, hb₁.le⟩
    · intro n; norm_num
    · intro n; exact ⟨(hbound (n+1)).1.le, (hbound (n+1)).2.trans hb₁.le⟩
  · exact tendsto_const_nhds
  · have h := (rho_tendsto hmu hd).const_mul (b*r)
    simpa [starProfile, r, pow_succ, mul_assoc, mul_comm, mul_left_comm] using h
  · have h := (rho_tendsto hmu hd).const_mul (b*r)
    simpa [starProfile, r, pow_succ, mul_assoc, mul_comm, mul_left_comm] using h

theorem small_lower_first_site {a d : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hd : d ≤ (1-a)^2/4) :
    0 ≤ ray a d 0 ((1+a)/2) ((1+a)/2) := by
  have h := mul_nonneg (show 0 ≤ (1+a)/2 by linarith)
    (show 0 ≤ (1-a)^2/4-d by linarith)
  unfold ray f
  nlinarith

theorem merging_small_first_site {a d r : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hd₀ : 0 < d) (hd : d ≤ a^2/4) (hr : r ≤ 1) :
    ray a d 1 (a/2) (a/2*r) ≤ 0 := by
  have h₁ := mul_nonneg (show 0 ≤ 1-a/2 by linarith)
    (show 0 ≤ a^2/4-d by linarith)
  have h₂ := mul_nonneg (show 0 ≤ d*a/2 by positivity) (sub_nonneg.mpr hr)
  unfold ray f
  nlinarith

end
end Pinning.Lattice
