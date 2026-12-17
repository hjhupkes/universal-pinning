import Pinning.JunctionTaylor
import Pinning.Graph
import Mathlib.Tactic.GCongr

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def sampledProfile (b s : ℝ) : Vertex → ℝ :=
  starProfile b (fun n => continuumHigh b (((n:ℝ)+1)*s))
    (fun n => continuumLow b (((n:ℝ)+1)*s))

def sampleD (b c : ℝ) := max 1
  (max (sampleK b*Real.exp (sampleL b)/(12*(c-b))) (1/(2*sampleKappa b)))

theorem sample_ray_stencil {b c d s : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z)
    (hd : 0 < d) (hs : 0 < s) (hs₁ : s ≤ 1) (hscale : d*s^2=1)
    (hreserve : sampleK b*Real.exp (sampleL b)/(12*d) ≤ c-b) (n : ℕ) :
    ray c d (Z ((n:ℝ)*s)) (Z (((n:ℝ)+1)*s)) (Z (((n:ℝ)+2)*s)) ≤ 0 := by
  let x := ((n:ℝ)+1)*s
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hx : s ≤ x := by dsimp [x]; nlinarith
  have hr := (sample_profile_calculus hb₀ hb₁ hZ x (hs.le.trans hx)).1
  have hm : x-s=(n:ℝ)*s := by dsimp [x]; ring
  have hp : x+s=((n:ℝ)+2)*s := by dsimp [x]; ring
  have hdv : d=1/s^2 := (eq_div_iff (pow_ne_zero 2 hs.ne')).mpr hscale
  have herr := sample_centered_remainder hb₀ hb₁ hZ hs hx
  rw [hm,hp] at herr
  have hcoef : sampleK b*Real.exp (sampleL b*s) ≤ sampleK b*Real.exp (sampleL b) := by
    apply mul_le_mul_of_nonneg_left _ (sampleK_nonneg hb₀ hb₁)
    exact Real.exp_le_exp.mpr (by nlinarith [sampleL_nonneg hb₀ hb₁])
  have herr' : |d*(Z ((n:ℝ)*s)-2*Z x+Z (((n:ℝ)+2)*s))-iteratedDeriv 2 Z x| ≤
      (sampleK b*Real.exp (sampleL b)/(12*d))*weight (Z x) := by
    have hw := weight_nonneg hr.1.le hr.2.le
    have hmul := mul_le_mul_of_nonneg_right hcoef hw
    have hmul' := mul_le_mul_of_nonneg_right hmul (sq_nonneg s)
    rw [hdv]
    convert herr.trans (show sampleK b*Real.exp (sampleL b*s)*weight (Z x)*s^2/12 ≤
        sampleK b*Real.exp (sampleL b)*weight (Z x)*s^2/12 by linarith) using 1 <;>
      field_simp <;> ring
  exact sampled_ray_nonpositive hr.1.le hr.2.le
    (by rw [sample_second_derivative hb₀ hb₁ hZ (hs.le.trans hx)]; ring) herr' hreserve

theorem sampled_hub_stencil {b c d s : ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1/2) (hbc : b ≤ c) (hQ : thresholdQ b < 0)
    (hd : 0 < d) (hs : 0 < s) (hscale : d*s^2=1)
    (hreserve : 1/(2*sampleKappa b) ≤ d) :
    hub c d (continuumHigh b s) (continuumLow b s) (continuumLow b s) b ≤ 0 := by
  have hk := sampleKappa_positive hb₀ hb₁ hQ
  have hbound := mul_le_mul_of_nonneg_left (sampled_junction_difference hb₀
    (show b < 1 by linarith) hs) hd.le
  have hD : 1 ≤ 2*sampleKappa b*d := by
    have h := (div_le_iff₀ (show 0 < 2*sampleKappa b by positivity)).mp hreserve
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hD (sq_nonneg s)
  have hcancel : 2*sampleKappa b*d*s^2=2*sampleKappa b := by rw [mul_assoc,hscale,mul_one]
  have hsbound : s^2 ≤ 2*sampleKappa b := by linarith
  have hinner : -sampleKappa b*s+s^3/2 ≤ 0 := by
    nlinarith [mul_nonneg hs.le (show 0 ≤ 2*sampleKappa b-s^2 by linarith)]
  have hreact : f c b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (weight_nonneg hb₀.le (by linarith)) (sub_nonpos.mpr hbc)
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos hd.le hinner
  dsimp [hub]
  nlinarith

theorem sampled_connection_barrier_scaled {b c d s : ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1/2) (hbc : b ≤ c) (hQ : thresholdQ b < 0)
    (hd : 0 < d) (hs : 0 < s) (hs₁ : s ≤ 1) (hscale : d*s^2=1)
    (hray : sampleK b*Real.exp (sampleL b)/(12*d) ≤ c-b)
    (hhub : 1/(2*sampleKappa b) ≤ d) :
    IsConnectionBarrier c d (sampledProfile b s) := by
  have hb : b < 1 := by linarith
  have hX : IsSampleProfile b (continuumHigh b) := Or.inr rfl
  have hY : IsSampleProfile b (continuumLow b) := Or.inl rfl
  have hnst (n : ℕ) : 0 ≤ ((n:ℝ)+1)*s := by positivity
  have hrawX := sample_ray_stencil hb₀ hb hX hd hs hs₁ hscale hray
  have hrawY := sample_ray_stencil hb₀ hb hY hd hs hs₁ hscale hray
  have hXL := (continuumHigh_properties hb₀ hb).1
  have hYL := (continuumLow_properties hb₀ hb).1
  have hn : Filter.Tendsto (fun n : ℕ => ((n:ℝ)+1)*s) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)*s) (fun n => by nlinarith)
      (Filter.Tendsto.atTop_mul_const hs (tendsto_natCast_atTop_atTop (R:=ℝ)))
  refine ⟨star_supersolution ?_ ?_ ?_ ?_ ?_,?_,?_,?_,?_⟩
  · simpa using sampled_hub_stencil hb₀ hb₁ hbc hQ hd hs hscale hhub
  · convert hrawX 0 using 1 <;> norm_num [hXL]
  · convert hrawY 0 using 1 <;> norm_num [hYL]
  · intro n
    convert hrawX (n+1) using 1 <;> push_cast <;> ring
  · intro n
    convert hrawY (n+1) using 1 <;> push_cast <;> ring
  · apply star_range ⟨hb₀.le,hb.le⟩
    · intro n
      have h := (sample_profile_calculus hb₀ hb hX _ (hnst n)).1
      exact ⟨h.1.le,h.2.le⟩
    · intro n
      have h := (sample_profile_calculus hb₀ hb hY _ (hnst n)).1
      exact ⟨h.1.le,h.2.le⟩
  · exact (continuumHigh_properties hb₀ hb).2.2.2.1.comp hn
  · exact (continuumLow_properties hb₀ hb).2.2.2.1.comp hn
  · exact (continuumLow_properties hb₀ hb).2.2.2.1.comp hn

theorem sampled_connection_barrier {b c d : ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1/2) (hbc : b < c) (hQ : thresholdQ b < 0)
    (hD : sampleD b c ≤ d) :
    IsConnectionBarrier c d (sampledProfile b (1/Real.sqrt d)) := by
  have hd₁ : 1 ≤ d := (le_max_left _ _).trans hD
  have hd : 0 < d := by linarith
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hs₁ : 1 ≤ Real.sqrt d := by simpa using Real.sqrt_le_sqrt hd₁
  have hrayD : sampleK b*Real.exp (sampleL b)/(12*(c-b)) ≤ d :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hD
  have hhubD : 1/(2*sampleKappa b) ≤ d :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hD
  have hscale : d*(1/Real.sqrt d)^2=1 := by
    rw [div_pow,one_pow,Real.sq_sqrt hd.le]; field_simp
  have hreserve : sampleK b*Real.exp (sampleL b)/(12*d) ≤ c-b := by
    apply (div_le_iff₀ (show 0 < 12*d by positivity)).mpr
    have h := (div_le_iff₀ (show 0 < 12*(c-b) by linarith)).mp hrayD
    nlinarith
  exact sampled_connection_barrier_scaled hb₀ hb₁ hbc.le hQ hd (one_div_pos.mpr hs)
    ((div_le_one hs).mpr hs₁) hscale hreserve hhubD

end
end Pinning.Lattice
