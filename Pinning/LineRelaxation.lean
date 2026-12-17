import Pinning.Cooperative
import Pinning.StationarySpatialOrder

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- A small explicit relaxation step for the ordinary lattice equation. -/
def lineRelax (a d t : ℝ) (v : ℤ → ℝ) (k : ℤ) : ℝ :=
  v k + t * lineResidual a d v k

theorem line_relax_difference_lower {a d t : ℝ} {u v : ℤ → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hu : ∀ k, 0 ≤ u k ∧ u k ≤ 1) (hv : ∀ k, 0 ≤ v k ∧ v k ≤ 1)
    (ho : ∀ k, u k ≤ v k) (k : ℤ) :
    (1-t*(2*d+1))*(v k-u k) +
      t*d*((v (k-1)-u (k-1))+(v (k+1)-u (k+1))) ≤
        lineRelax a d t v k-lineRelax a d t u k := by
  have hf := (cubic_secant_bounds ha.1 ha.2 (hu k).1 (hv k).2 (ho k)).1
  have hm := mul_le_mul_of_nonneg_left hf ht
  dsimp [lineRelax,lineResidual,ray]
  nlinarith

theorem line_relax_order {a d t : ℝ} {u v : ℤ → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (htop : t*(2*d+1) ≤ 1)
    (hu : ∀ k, 0 ≤ u k ∧ u k ≤ 1) (hv : ∀ k, 0 ≤ v k ∧ v k ≤ 1)
    (ho : ∀ k, u k ≤ v k) : ∀ k, lineRelax a d t u k ≤ lineRelax a d t v k := by
  intro k
  have h := line_relax_difference_lower ha hd ht hu hv ho k
  have h₀ := mul_nonneg (sub_nonneg.mpr htop) (sub_nonneg.mpr (ho k))
  have h₁ := mul_nonneg (mul_nonneg ht hd)
    (add_nonneg (sub_nonneg.mpr (ho (k-1))) (sub_nonneg.mpr (ho (k+1))))
  linarith

theorem line_relax_bounds {a d t : ℝ} {v : ℤ → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (htop : t*(2*d+1) ≤ 1) (hv : ∀ k, 0 ≤ v k ∧ v k ≤ 1) :
    ∀ k, 0 ≤ lineRelax a d t v k ∧ lineRelax a d t v k ≤ 1 := by
  have h0 := line_relax_order ha hd ht htop
    (u := fun _ => 0) (by intro k; norm_num) hv (fun k => (hv k).1)
  have h1 := line_relax_order ha hd ht htop hv
    (v := fun _ => 1) (by intro k; norm_num) (fun k => (hv k).2)
  intro k
  simpa [lineRelax,lineResidual,ray,f,show (1:ℝ)-2+1=0 by norm_num] using And.intro (h0 k) (h1 k)

theorem line_relax_antitone {a d t : ℝ} {v : ℤ → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (htop : t*(2*d+1) ≤ 1) (hv : ∀ k, 0 ≤ v k ∧ v k ≤ 1)
    (hm : Antitone v) : Antitone (lineRelax a d t v) := by
  intro k l hkl
  have h := line_relax_order ha hd ht htop
    (u := fun i => v (i+l)) (v := fun i => v (i+k))
    (fun i => hv _) (fun i => hv _) (fun i => hm (by omega)) 0
  simpa [lineRelax,lineResidual,ray,add_comm,sub_eq_add_neg] using h

theorem line_subsolution_below_relax {a d t : ℝ} {v : ℤ → ℝ}
    (ht : 0 ≤ t) (hs : ∀ k, 0 ≤ lineResidual a d v k) :
    ∀ k, v k ≤ lineRelax a d t v k := by
  intro k
  exact le_add_of_nonneg_right (mul_nonneg ht (hs k))

theorem line_relax_subsolution {a d t : ℝ} {v : ℤ → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (ht : 0 < t)
    (htop : t*(2*d+1) ≤ 1) (hv : ∀ k, 0 ≤ v k ∧ v k ≤ 1)
    (hs : ∀ k, 0 ≤ lineResidual a d v k) :
    ∀ k, 0 ≤ lineResidual a d (lineRelax a d t v) k := by
  have hw := line_relax_bounds ha hd ht.le htop hv
  have h := line_relax_order ha hd ht.le htop hv hw
    (line_subsolution_below_relax ht.le hs)
  intro k
  have hk := h k
  change lineRelax a d t v k ≤ lineRelax a d t v k +
    t*lineResidual a d (lineRelax a d t v) k at hk
  nlinarith

/-- A strictly positive old residual gives strictly positive new residual
    at the same site and its two neighbours. -/
theorem line_relax_strict_residual {a d t : ℝ} {v : ℤ → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 < d) (ht : 0 < t)
    (htop : t*(2*d+1) < 1) (hv : ∀ k, 0 ≤ v k ∧ v k ≤ 1)
    (hs : ∀ k, 0 ≤ lineResidual a d v k) (k : ℤ)
    (hp : 0 < lineResidual a d v (k-1) ∨ 0 < lineResidual a d v k ∨
      0 < lineResidual a d v (k+1)) :
    0 < lineResidual a d (lineRelax a d t v) k := by
  have hw := line_relax_bounds ha hd.le ht.le htop.le hv
  have h := line_relax_difference_lower ha hd.le ht.le hv hw
    (line_subsolution_below_relax ht.le hs) k
  have hcoef : 0 < 1-t*(2*d+1) := sub_pos.mpr htop
  have htd : 0 < t*d := mul_pos ht hd
  have hnon := line_relax_subsolution ha hd.le ht htop.le hv hs k
  have h0 := hs k
  have hm := hs (k-1)
  have hp1 := hs (k+1)
  simp only [lineRelax,add_sub_cancel_left] at h
  have hc := mul_nonneg hcoef.le (mul_nonneg ht.le h0)
  have hn := mul_nonneg htd.le (add_nonneg (mul_nonneg ht.le hm) (mul_nonneg ht.le hp1))
  rcases hp with hp | hp | hp
  · have hpos := mul_pos htd (mul_pos ht hp)
    have hrest := mul_nonneg htd.le (mul_nonneg ht.le hp1)
    nlinarith
  · have hpos := mul_pos hcoef (mul_pos ht hp)
    nlinarith
  · have hpos := mul_pos htd (mul_pos ht hp)
    have hrest := mul_nonneg htd.le (mul_nonneg ht.le hm)
    nlinarith

theorem line_relax_tendsto {a d t c : ℝ} {v : ℤ → ℝ} {l : Filter ℤ}
    (hl : Filter.Tendsto v l (nhds c))
    (hm : Filter.Tendsto (fun k => v (k-1)) l (nhds c))
    (hp : Filter.Tendsto (fun k => v (k+1)) l (nhds c)) :
    Filter.Tendsto (lineRelax a d t v) l (nhds (c+t*f a c)) := by
  have hf := (derivative_f a c).continuousAt.tendsto.comp hl
  have h := hl.add ((((hm.sub (hl.const_mul 2)).add hp).const_mul d).add hf |>.const_mul t)
  have he : c+t*(d*(c-2*c+c)+f a c)=c+t*f a c := by ring
  rw [he] at h
  exact h

end
end Pinning.Lattice
