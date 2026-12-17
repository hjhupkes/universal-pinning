import Pinning.ParameterRegions
import Mathlib.Analysis.SpecialFunctions.Sigmoid

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- Constants in the manuscript's detuning-to-height lemma. -/
def amplitudeAllowance (a b : ℝ) : ℝ := (b-a)*(1-a)/16
def amplitudeHeight (a b : ℝ) : ℝ := 1-amplitudeAllowance a b
def amplitudeRate (a : ℝ) : ℝ := (1-a)/8
def amplitudeQ (a b h s : ℝ) : ℝ :=
  (b-a)*(1-s)+(1-h)*s*((1+h)*s-(1+a))

theorem amplitude_constants {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    0 < amplitudeAllowance a b ∧ amplitudeAllowance a b ≤ b-a ∧
      amplitudeAllowance a b ≤ (1-a)/16 ∧
      a < amplitudeHeight a b ∧ amplitudeHeight a b < 1 ∧
      0 < amplitudeRate a := by
  have ha1 : a < 1 := hab.trans hb
  have hd : 0 < b-a := sub_pos.mpr hab
  have hd1 : b-a < 1 := by linarith
  have hm := mul_pos hd (sub_pos.mpr ha1)
  have h1 := mul_nonneg hd.le ha.le
  have h2 := mul_nonneg (show 0 ≤ 1-(b-a) by linarith) (sub_nonneg.mpr ha1.le)
  dsimp [amplitudeAllowance, amplitudeHeight, amplitudeRate]
  refine ⟨by positivity, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by positivity⟩

theorem amplitude_identity (a b h s : ℝ) :
    f a (h*s)-h*f b s = h*s*amplitudeQ a b h s := by
  unfold f amplitudeQ
  ring

/-- The whole scalar inequality, with exactly the constants used in the paper. -/
theorem amplitude_Q_lower {a b h s : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hh : amplitudeHeight a b ≤ h) (hh1 : h ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    amplitudeRate a*(1-h) ≤ amplitudeQ a b h s := by
  obtain ⟨hE,hEd,hEa,haH,_,hk⟩ := amplitude_constants ha hab hb
  have ha1 := hab.trans hb
  have he : 0 ≤ 1-h := sub_nonneg.mpr hh1
  have heE : 1-h ≤ amplitudeAllowance a b := by
    dsimp [amplitudeHeight] at hh; linarith
  have hh0 : 0 ≤ h := (ha.trans_le (haH.le.trans hh)).le
  have hd : 0 ≤ b-a := sub_nonneg.mpr hab.le
  have he_small : 1-h ≤ (1-a)/16 := heE.trans hEa
  by_cases hcut : s ≤ (3+a)/4
  · have hbr : -2 ≤ (1+h)*s-(1+a) := by
      nlinarith [mul_nonneg (show 0 ≤ 1+h by linarith) hs]
    have hterm : -2*(1-h) ≤ (1-h)*s*((1+h)*s-(1+a)) := by
      have hprod := mul_nonneg (mul_nonneg he hs) (show 0 ≤ (1+h)*s-(1+a)+2 by linarith)
      have hes := mul_nonneg he (sub_nonneg.mpr hs1)
      nlinarith
    have hfirst := mul_nonneg hd (show 0 ≤ (3+a)/4-s by linarith)
    have hke := mul_nonneg (show 0 ≤ 1-a by linarith) (sub_nonneg.mpr (heE.trans hEd))
    dsimp [amplitudeQ, amplitudeRate]
    dsimp [amplitudeAllowance] at heE
    nlinarith
  · have hsHalf : 1/2 ≤ s := by linarith
    have hbr : (1-a)/4 ≤ (1+h)*s-(1+a) := by
      have hes := mul_nonneg he (sub_nonneg.mpr hs1)
      nlinarith
    have hp := mul_le_mul_of_nonneg_left hbr (mul_nonneg he hs)
    have hhalf := mul_nonneg (mul_nonneg he (show 0 ≤ 1-a by linarith))
      (show 0 ≤ s-1/2 by linarith)
    have hfirst := mul_nonneg hd (sub_nonneg.mpr hs1)
    dsimp [amplitudeQ, amplitudeRate]
    nlinarith

theorem residual_amplitude_identity (a b d h : ℝ) (U : Vertex → ℝ) (x : Vertex) :
    residual a d (fun y => h*U y) x-h*residual b d U x =
      h*U x*amplitudeQ a b h (U x) := by
  have hi := amplitude_identity a b h (U x)
  cases x with
  | junction => dsimp [residual,hub]; nlinarith [hi]
  | site j n => cases n <;> dsimp [residual,ray] <;> nlinarith [hi]

/-- A logistic amplitude with prescribed initial height. Choosing a sigmoid
    preimage avoids importing any unproved scalar ODE existence assertion. -/
theorem exists_amplitude_path {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ h : ℝ → ℝ, h 0=amplitudeHeight a b ∧ Continuous h ∧
      (∀ t, 0 ≤ t → amplitudeHeight a b ≤ h t ∧ h t ≤ 1) ∧
      (∀ t, HasDerivAt h (amplitudeRate a*h t*(1-h t)) t) ∧
      Filter.Tendsto h Filter.atTop (nhds 1) := by
  obtain ⟨_,_,_,haH,hH1,hk⟩ := amplitude_constants ha hab hb
  obtain ⟨r,hr⟩ := Real.range_sigmoid.symm ▸
    (show amplitudeHeight a b ∈ Set.Ioo (0:ℝ) 1 from ⟨ha.trans haH,hH1⟩)
  refine ⟨fun t => Real.sigmoid (amplitudeRate a*t+r),?_,?_,?_,?_,?_⟩
  · simpa using hr
  · exact continuous_sigmoid.comp (continuous_const.mul continuous_id |>.add continuous_const)
  · intro t ht
    constructor
    · rw [← hr]
      exact Real.sigmoid_monotone (by nlinarith)
    · exact Real.sigmoid_le_one _
  · intro t
    convert (Real.hasDerivAt_sigmoid (amplitudeRate a*t+r)).comp t
      (((hasDerivAt_id t).const_mul (amplitudeRate a)).add_const r) using 1 <;>
      (try { funext s; rfl }); ring
  · exact Real.tendsto_sigmoid_atTop.comp
      (Filter.tendsto_atTop_add_const_right _ r
        (Filter.tendsto_id.const_mul_atTop hk))

/-- Full detuning-to-height transfer for an actual global orbit. No time
    monotonicity of the source orbit is assumed. -/
theorem high_orbit_amplitude_transfer {a b d : ℝ} {P : Vertex → ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hd : 0 ≤ d)
    (hp : HighOrbit b d P) :
    HighOrbit a d (fun x => amplitudeHeight a b*P x) := by
  obtain ⟨p,hp,hplim⟩ := hp
  obtain ⟨h,hhi,hc,hr,hder,hlim⟩ := exists_amplitude_path ha hab hb
  have ha1 := hab.trans hb
  obtain ⟨_,_,_,haH,hH1,_⟩ := amplitude_constants ha hab hb
  have hPr (x : Vertex) : 0 ≤ P x ∧ P x ≤ 1 := by
    simpa only [hp.1] using hp.2.2.1 x 0 le_rfl
  have hinitr (x : Vertex) : 0 ≤ amplitudeHeight a b*P x ∧ amplitudeHeight a b*P x ≤ 1 :=
    ⟨mul_nonneg (ha.trans haH).le (hPr x).1,
      (mul_le_mul_of_nonneg_left (hPr x).2 (ha.trans haH).le).trans (by simpa using hH1.le)⟩
  obtain ⟨u,hu⟩ := exists_global_junction_orbit ⟨ha.le,ha1.le⟩ hd hinitr
  have hVr (x : Vertex) (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ h t*p t x ∧ h t*p t x ≤ 1 :=
    ⟨mul_nonneg ((ha.trans haH).le.trans (hr t ht).1) (hp.2.2.1 x t ht).1,
      (mul_le_mul_of_nonneg_left (hp.2.2.1 x t ht).2
        ((ha.trans haH).le.trans (hr t ht).1)).trans (by simpa using (hr t ht).2)⟩
  have hcmp (x : Vertex) (T : ℝ) (hT : 0 ≤ T) : h T*p T x ≤ u T x := by
    apply classical_junction_comparison ha.le ha1.le hd hT
      (u:=fun t y => h t*p t y) (v:=u)
      (du:=fun t y => amplitudeRate a*h t*(1-h t)*p t y+h t*residual b d (p t) y)
      (dv:=fun t y => residual a d (u t) y)
      (fun y => hc.continuousOn.mul ((hp.2.1 y).mono (fun _ ht => ht.1)))
      (fun y => (hu.2.1 y).mono (fun _ ht => ht.1))
      (fun y t ht => (hder t).mul (hp.2.2.2 y t ht.1))
      (fun y t ht => hu.2.2.2 y t ht.1)
      (fun y t ht => hVr y t ht.1) (fun y t ht => hu.2.2.1 y t ht.1)
      (fun y t ht => ?_) (fun _ _ _ => le_rfl) (fun y => ?_) x T ⟨hT,le_rfl⟩
    · have hs := amplitude_Q_lower ha hab hb (hr t ht.1.le).1 (hr t ht.1.le).2
        (hp.2.2.1 y t ht.1.le).1 (hp.2.2.1 y t ht.1.le).2
      have hm := mul_le_mul_of_nonneg_left hs
        (mul_nonneg ((ha.trans haH).le.trans (hr t ht.1.le).1) (hp.2.2.1 y t ht.1.le).1)
      have hi := residual_amplitude_identity a b d (h t) (p t) y
      nlinarith [hi]
    · rw [hhi, hp.1, hu.1]
  refine ⟨u,hu,fun x => ?_⟩
  have hl : Filter.Tendsto (fun t => h t*p t x) Filter.atTop (nhds 1) := by
    simpa using hlim.mul (hplim x)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    ((Filter.eventually_ge_atTop (0:ℝ)).mono (fun t ht => hcmp x t ht))
    ((Filter.eventually_ge_atTop (0:ℝ)).mono (fun t ht => (hu.2.2.1 x t ht).2))

end
end Pinning.Lattice
