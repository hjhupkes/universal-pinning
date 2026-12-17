import Pinning.FiniteLineRelaxation
import Pinning.LineClipping
import Mathlib.Data.Int.Interval

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem cubic_derivative_endpoint_upper {a u : ℝ} (ha : 0 ≤ a ∧ a ≤ 1)
    (hu : 0 ≤ u ∧ u ≤ 1) :
    f' a u ≤ 4*u-a ∧ f' a u ≤ 4*(1-u)-(1-a) := by
  have hlow : ∀ b x : ℝ, b ≤ 1 → 0 ≤ x → f' b x ≤ 4*x-b := by
    intro b x hb hx
    have h := mul_nonneg (sub_nonneg.mpr hb) hx
    dsimp [f']
    nlinarith [sq_nonneg x]
  refine ⟨hlow a u ha.2 hu.1,?_⟩
  have h := hlow (1-a) (1-u) (by linarith [ha.1]) (by linarith [hu.2])
  have he : f' (1-a) (1-u)=f' a u := by dsimp [f']; ring
  rwa [he] at h

theorem downward_reaction_gain {a u e kappa : ℝ} (he : 0 < e)
    (hf : ∀ x, u-e < x → x < u → f' a x ≤ -kappa) :
    kappa*e ≤ f a (u-e)-f a u := by
  have hlt : u-e < u := by linarith
  obtain ⟨c,hc,heq⟩ := exists_hasDerivAt_eq_slope (f a) (f' a) hlt
    (fun x _ => (derivative_f a x).continuousAt.continuousWithinAt)
    (fun x _ => derivative_f a x)
  have hid : f' a c*e=f a u-f a (u-e) := by
    have h := (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hlt))).mp heq
    convert h using 1; ring
  have h := mul_le_mul_of_nonneg_right (hf c hc.1 hc.2) he.le
  nlinarith

theorem clipped_line_residual_lower {a d e : ℝ} {p : ℤ → ℝ}
    (hd : 0 ≤ d) (k : ℤ) (hp : e ≤ p k) :
    lineResidual a d p k+f a (p k-e)-f a (p k) ≤
      lineResidual a d (clippedLine p e) k := by
  have hl := le_max_right 0 (p (k-1)-e)
  have hr := le_max_right 0 (p (k+1)-e)
  have h := mul_nonneg hd (show 0 ≤
    max 0 (p (k-1)-e)-(p (k-1)-e)+max 0 (p (k+1)-e)-(p (k+1)-e) by linarith)
  dsimp [lineResidual,ray,clippedLine]
  rw [max_eq_right (sub_nonneg.mpr hp)]
  nlinarith

theorem finite_positive_residual_floor {a d : ℝ} {p : ℤ → ℝ} {K : Finset ℤ}
    (hp : ∀ k ∈ K, 0 < lineResidual a d p k) :
    ∃ R : ℝ, 0 < R ∧ ∀ k ∈ K, R ≤ lineResidual a d p k := by
  classical
  by_cases hK : K.Nonempty
  · refine ⟨K.inf' hK (lineResidual a d p),?_,?_⟩
    · exact (Finset.lt_inf'_iff hK).mpr hp
    · intro k hk
      exact Finset.inf'_le _ hk
  · exact ⟨1,zero_lt_one,fun k hk => False.elim (hK ⟨k,hk⟩)⟩

/-- Finite strictification, endpoint stability and clipping give a single
    positive reserve on the entire positive support. -/
theorem exists_uniform_clipped_reserve {a d : ℝ} {s : ℤ → ℝ}
    (ha : 0 < a ∧ a < 1) (hd : 0 < d)
    (hsr : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hs : ∀ k, 0 ≤ lineResidual a d s k)
    (hsm : Antitone s) (hsl : Filter.Tendsto s Filter.atBot (nhds 1))
    (hsrgt : Filter.Tendsto s Filter.atTop (nhds 0))
    (hstrict : ∃ i, 0 < lineResidual a d s i) :
    ∃ (p : ℤ → ℝ) (e eta : ℝ), 0 < e ∧ e < 1-a ∧ 0 < eta ∧
      (∀ k, 0 ≤ p k ∧ p k ≤ 1) ∧ Antitone p ∧
      Filter.Tendsto p Filter.atBot (nhds 1) ∧ Filter.Tendsto p Filter.atTop (nhds 0) ∧
      (∀ k, 0 < clippedLine p e k → eta ≤ lineResidual a d (clippedLine p e) k) ∧
      (∀ k, 0 ≤ lineResidual a d (clippedLine p e) k) := by
  classical
  let sigma : ℝ := min (a/24) ((1-a)/24)
  have hsigma : 0 < sigma := lt_min (by linarith) (by linarith)
  have hsigA : 24*sigma ≤ a := by have h := min_le_left (a/24) ((1-a)/24); dsimp [sigma]; linarith
  have hsigB : 24*sigma ≤ 1-a := by have h := min_le_right (a/24) ((1-a)/24); dsimp [sigma]; linarith
  have hsigma1 : sigma < 1/4 := by linarith [ha.1]
  let kappa : ℝ := min a (1-a)/2
  have hkappa : 0 < kappa :=
    div_pos (lt_min ha.1 (sub_pos.mpr ha.2)) (by norm_num)
  have hkA : kappa ≤ a/2 := by dsimp [kappa]; linarith [min_le_left a (1-a)]
  have hkB : kappa ≤ (1-a)/2 := by dsimp [kappa]; linarith [min_le_right a (1-a)]
  obtain ⟨L,hL⟩ := Filter.eventually_atBot.mp (hsl.eventually (eventually_gt_nhds
    (show 1-sigma < 1 by linarith)))
  obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp (hsrgt.eventually (eventually_lt_nhds hsigma))
  let K : Finset ℤ := Finset.Icc L J
  obtain ⟨p,hpr,hpm,hps,hpl,hprgt,hclose,hpos⟩ :=
    finite_core_strictification ⟨ha.1.le,ha.2.le⟩ hd (show 0 < sigma/2 by positivity)
      hsr hs hsm hsl hsrgt hstrict K
  obtain ⟨R,hR,hfloor⟩ := finite_positive_residual_floor hpos
  let e : ℝ := min (sigma/2) (min ((1-a)/2) (R/4))
  have he : 0 < e := lt_min (by positivity)
    (lt_min (div_pos (sub_pos.mpr ha.2) (by norm_num)) (by positivity))
  have hes : e ≤ sigma := by
    have h := min_le_left (sigma/2) (min ((1-a)/2) (R/4))
    change e ≤ sigma/2 at h
    linarith
  have hea : e < 1-a := by
    have h := (min_le_right (sigma/2) (min ((1-a)/2) (R/4))).trans (min_le_left _ _)
    change e ≤ (1-a)/2 at h
    linarith [ha.2]
  have heR : e ≤ R/4 :=
    (min_le_right (sigma/2) (min ((1-a)/2) (R/4))).trans (min_le_right _ _)
  let eta : ℝ := min (kappa*e) (R/2)
  have heta : 0 < eta := lt_min (mul_pos hkappa he) (by positivity)
  have hreserve : ∀ k, 0 < clippedLine p e k →
      eta ≤ lineResidual a d (clippedLine p e) k := by
    intro k hp
    have hep : e < p k := by
      by_contra hn
      have hz : clippedLine p e k=0 := max_eq_left (by linarith)
      linarith
    have hbase := clipped_line_residual_lower (a:=a) hd.le k hep.le
    by_cases hlow : p k < 2*sigma
    · have hgain := downward_reaction_gain (a:=a) (u:=p k) he (kappa:=kappa) (by
        intro x hx hx'
        have hxr : 0 ≤ x ∧ x ≤ 1 := ⟨by linarith,by linarith [(hpr k).2]⟩
        have hb := (cubic_derivative_endpoint_upper ⟨ha.1.le,ha.2.le⟩ hxr).1
        linarith)
      have hη := min_le_left (kappa*e) (R/2)
      change eta ≤ kappa*e at hη
      linarith [hps k]
    · by_cases hhigh : 1-2*sigma < p k
      · have hgain := downward_reaction_gain (a:=a) (u:=p k) he (kappa:=kappa) (by
          intro x hx hx'
          have hxr : 0 ≤ x ∧ x ≤ 1 := ⟨by linarith,by linarith [(hpr k).2]⟩
          have hb := (cubic_derivative_endpoint_upper ⟨ha.1.le,ha.2.le⟩ hxr).2
          linarith)
        have hη := min_le_left (kappa*e) (R/2)
        change eta ≤ kappa*e at hη
        linarith [hps k]
      · have hk : k ∈ K := by
          apply Finset.mem_Icc.mpr
          constructor
          · by_contra hn
            have hbad := hL k (by omega)
            linarith [(hclose k).1]
          · by_contra hn
            have hbad := hJ k (by omega)
            linarith [(hclose k).2]
        have hRk := hfloor k hk
        have hf := (cubic_secant_bounds ha.1.le ha.2.le
          (u:=p k-e) (by linarith) (hpr k).2 (by linarith : p k-e ≤ p k)).2
        have hη := min_le_right (kappa*e) (R/2)
        change eta ≤ R/2 at hη
        linarith
  refine ⟨p,e,eta,he,hea,heta,hpr,hpm,hpl,hprgt,hreserve,?_⟩
  intro k
  by_cases hp : 0 < clippedLine p e k
  · exact heta.le.trans (hreserve k hp)
  · have hz : clippedLine p e k=0 := le_antisymm (le_of_not_gt hp) (le_max_left _ _)
    change 0 ≤ ray a d (clippedLine p e (k-1)) (clippedLine p e k) (clippedLine p e (k+1))
    rw [hz]
    simpa [ray,f,clippedLine] using mul_nonneg hd.le
      (add_nonneg (le_max_left 0 (p (k-1)-e)) (le_max_left 0 (p (k+1)-e)))

end
end Pinning.Lattice
