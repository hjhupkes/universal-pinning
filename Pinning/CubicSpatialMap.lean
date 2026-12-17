import Pinning.RelativeActionCalculus
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def complexCubic (b u : ℂ) : ℂ := u*(1-u)*(u-b)

def cubicSpatialMap (b d : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.2,2*p.2-p.1-complexCubic b p.2/d)

def cubicSpatialInverse (b d : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (2*p.1-p.2-complexCubic b p.1/d,p.1)

theorem cubic_spatial_left_inverse (b d : ℂ) :
    Function.LeftInverse (cubicSpatialInverse b d) (cubicSpatialMap b d) := by
  intro p
  apply Prod.ext
  · dsimp [cubicSpatialInverse,cubicSpatialMap]
    ring
  · rfl

theorem cubic_spatial_right_inverse (b d : ℂ) :
    Function.RightInverse (cubicSpatialInverse b d) (cubicSpatialMap b d) := by
  intro p
  apply Prod.ext
  · rfl
  · dsimp [cubicSpatialInverse,cubicSpatialMap]
    ring

theorem cubic_spatial_map_analytic (b d : ℂ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (cubicSpatialMap b d) p := by
  have h : AnalyticAt ℂ (fun q : ℂ × ℂ => complexCubic b q.2) p :=
    (analyticAt_snd.mul (analyticAt_const.sub analyticAt_snd)).mul
      (analyticAt_snd.sub analyticAt_const)
  exact analyticAt_snd.prod
    (((analyticAt_const.mul analyticAt_snd).sub analyticAt_fst).sub h.div_const)

theorem cubic_spatial_inverse_analytic (b d : ℂ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (cubicSpatialInverse b d) p := by
  have h : AnalyticAt ℂ (fun q : ℂ × ℂ => complexCubic b q.1) p :=
    (analyticAt_fst.mul (analyticAt_const.sub analyticAt_fst)).mul
      (analyticAt_fst.sub analyticAt_const)
  exact (((analyticAt_const.mul analyticAt_fst).sub analyticAt_snd).sub h.div_const).prod analyticAt_fst

theorem cubic_spatial_biholomorphic (b d : ℂ) :
    Function.Bijective (cubicSpatialMap b d) ∧
      (∀ p, AnalyticAt ℂ (cubicSpatialMap b d) p) ∧
      (∀ p, AnalyticAt ℂ (cubicSpatialInverse b d) p) := by
  exact ⟨⟨(cubic_spatial_left_inverse b d).injective,
    (cubic_spatial_right_inverse b d).surjective⟩,
    cubic_spatial_map_analytic b d,cubic_spatial_inverse_analytic b d⟩

theorem complex_cubic_real (b u : ℝ) : complexCubic (b:ℂ) (u:ℂ)=(f b u:ℂ) := by
  simp only [complexCubic,f,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]

/-- Exact complex spatial encoding of the actual real stationary equation. -/
theorem stationary_spatial_encoding {b d : ℝ} (hd : d ≠ 0) (u : ℤ → ℝ) (k : ℤ) :
    cubicSpatialMap (b:ℂ) (d:ℂ) ((u (k-1):ℂ),(u k:ℂ))=
      ((u k:ℂ),(u (k+1):ℂ)) ↔ lineResidual b d u k=0 := by
  have hdC : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  have he : cubicSpatialMap (b:ℂ) (d:ℂ) ((u (k-1):ℂ),(u k:ℂ))=
      ((u k:ℂ),(u (k+1):ℂ)) ↔
      2*u k-u (k-1)-f b (u k)/d=u (k+1) := by
    simp only [cubicSpatialMap,Prod.mk.injEq,true_and,complex_cubic_real]
    norm_cast
  rw [he]
  dsimp only [lineResidual,ray]
  constructor
  · intro h
    have hm := (div_eq_iff hd).mp (show f b (u k)/d=2*u k-u (k-1)-u (k+1) by linarith)
    nlinarith
  · intro h
    have hm : f b (u k)=(2*u k-u (k-1)-u (k+1))*d := by nlinarith
    rw [(div_eq_iff hd).mpr hm]
    ring

end
end Pinning.Lattice
