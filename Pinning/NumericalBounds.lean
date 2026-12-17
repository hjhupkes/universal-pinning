import Pinning.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.GCongr

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def rayMargin (alpha b r d : ℝ) :=
  (b-alpha)/(11/10) - (r^4*(1/5)/(12*d))*Real.exp ((2/3)*r/Real.sqrt d)
def hubMargin (alpha b r d : ℝ) :=
  (r-2)*Real.sqrt d+(b-alpha)/(11/10) -
    ((r^3+2)*(2/5)/(6*Real.sqrt d))*Real.exp ((2/3)*r/Real.sqrt d)

theorem halfline_numeric_bound {alpha b r D L E nu : ℝ}
    (hD : 0<D) (hL : 0<L) (hLsq : L^2≤D) (hr : 2≤r)
    (hq : (2/3)*r/L<2)
    (hE : (2+(2/3)*r/L)/(2-(2/3)*r/L)≤E)
    (hR : nu≤(b-alpha)/(11/10)-(r^4*(1/5)/(12*D))*E)
    (hJ : nu≤(r-2)*L+(b-alpha)/(11/10)-((r^3+2)*(2/5)/(6*L))*E) :
    nu≤rayMargin alpha b r D ∧ nu≤hubMargin alpha b r D := by
  have hS := Real.sqrt_nonneg D
  have hS2 := Real.sq_sqrt hD.le
  have hLS : L≤Real.sqrt D := by nlinarith
  have hSpos : 0<Real.sqrt D := lt_of_lt_of_le hL hLS
  have hq₀ : 0≤(2/3)*r/L := by positivity
  have harg : (2/3)*r/Real.sqrt D ≤ (2/3)*r/L := by
    apply div_le_div_of_nonneg_left (by positivity) hL hLS
  have he : Real.exp ((2/3)*r/Real.sqrt D)≤E :=
    ((Real.exp_le_exp.mpr harg).trans (Real.exp_le_two_add_div_two_sub hq₀ hq)).trans hE
  have hEpos : 0≤E := (Real.exp_pos _).le.trans he
  have hRerr : (r^4*(1/5)/(12*D))*Real.exp ((2/3)*r/Real.sqrt D) ≤
      (r^4*(1/5)/(12*D))*E := by gcongr
  have hJerr : ((r^3+2)*(2/5)/(6*Real.sqrt D))*Real.exp ((2/3)*r/Real.sqrt D) ≤
      ((r^3+2)*(2/5)/(6*L))*E := by gcongr
  have hlead : (r-2)*L≤(r-2)*Real.sqrt D := by gcongr
  dsimp [rayMargin, hubMargin]
  constructor <;> linarith

/-- Exact real exponential/square-root evaluations for all four displayed diffusion half-lines. -/
theorem propagation_halfline_rows :
    ((1/1000:ℝ)≤rayMargin (71/200) (9/25) (41/20) 100 ∧
      (1/1000:ℝ)≤hubMargin (71/200) (9/25) (41/20) 100) ∧
    ((1/10000:ℝ)≤rayMargin (37/100) (93/250) (401/200) 180 ∧
      (1/10000:ℝ)≤hubMargin (37/100) (93/250) (401/200) 180) ∧
    ((1/10000:ℝ)≤rayMargin (149/400) (373/1000) (2001/1000) 800 ∧
      (1/10000:ℝ)≤hubMargin (149/400) (373/1000) (2001/1000) 800) ∧
    ((1/100000:ℝ)≤rayMargin (373/1000) (3731/10000) (10001/5000) 3500 ∧
      (1/100000:ℝ)≤hubMargin (373/1000) (3731/10000) (10001/5000) 3500) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply halfline_numeric_bound (L:=10) (E:=1147/1000) <;> norm_num
  · apply halfline_numeric_bound (L:=13) (E:=1109/1000) <;> norm_num
  · apply halfline_numeric_bound (L:=28) (E:=1049/1000) <;> norm_num
  · apply halfline_numeric_bound (L:=59) (E:=1023/1000) <;> norm_num

theorem margins_monotone {alpha b r D d : ℝ} (hr : 2≤r) (hD : 0<D) (hd : D≤d) :
    rayMargin alpha b r D≤rayMargin alpha b r d ∧
      hubMargin alpha b r D≤hubMargin alpha b r d := by
  have hd₀ : 0<d := hD.trans_le hd
  have hsD : 0<Real.sqrt D := Real.sqrt_pos.mpr hD
  have hsd : 0<Real.sqrt d := Real.sqrt_pos.mpr hd₀
  have hs := Real.sqrt_le_sqrt hd
  have harg : (2/3)*r/Real.sqrt d≤(2/3)*r/Real.sqrt D :=
    div_le_div_of_nonneg_left (by positivity) hsD hs
  have he := Real.exp_le_exp.mpr harg
  have hRerr : (r^4*(1/5)/(12*d))*Real.exp ((2/3)*r/Real.sqrt d)≤
      (r^4*(1/5)/(12*D))*Real.exp ((2/3)*r/Real.sqrt D) := by gcongr
  have hJerr : ((r^3+2)*(2/5)/(6*Real.sqrt d))*Real.exp ((2/3)*r/Real.sqrt d)≤
      ((r^3+2)*(2/5)/(6*Real.sqrt D))*Real.exp ((2/3)*r/Real.sqrt D) := by gcongr
  have hlead : (r-2)*Real.sqrt D≤(r-2)*Real.sqrt d := by gcongr
  dsimp [rayMargin, hubMargin]
  constructor <;> linarith

theorem all_larger_diffusion_margins {alpha b r D d nu : ℝ}
    (hr : 2≤r) (hD : 0<D) (hd : D≤d)
    (hrow : nu≤rayMargin alpha b r D ∧ nu≤hubMargin alpha b r D) :
    nu≤rayMargin alpha b r d ∧ nu≤hubMargin alpha b r d := by
  have hmono := margins_monotone (alpha:=alpha) (b:=b) hr hD hd
  exact ⟨hrow.1.trans hmono.1, hrow.2.trans hmono.2⟩

end
end Pinning.Lattice
