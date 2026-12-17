import Pinning.TimeComparison
import Pinning.Dynamics

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- The cooperative estimate uses only the actual three-point ray stencil. -/
theorem ray_cooperative_bound {a d B l u r L v R : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hl : l-L ≤ B) (hc : u-v ≤ B) (hr : r-R ≤ B) :
    ray a d l u r-ray a d L v R+(3*d+1)*(u-v) ≤ (3*d+2)*B := by
  have hf := reaction_shift_bound ha₀ ha₁ hu hv hB hc
  have h := mul_nonneg hd (show 0 ≤ 3*B-(l-L)-(u-v)-(r-R) by linarith)
  dsimp [ray]
  nlinarith

/-- At depth k the influence of an uncontrolled boundary has factorial decay.
    No equation is imposed at index zero, which can have a different neighbor. -/
theorem ray_locality_one_sided {a d T : ℝ} {u v : ℝ → ℕ → ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hd : 0 ≤ d) (hT : 0 ≤ T)
    (huc : ∀ n, ContinuousOn (fun t => u t n) (Set.Icc 0 T))
    (hvc : ∀ n, ContinuousOn (fun t => v t n) (Set.Icc 0 T))
    (huODE : ∀ n t, t ∈ Set.Ioo 0 T → HasDerivAt (fun s => u s (n+1))
      (ray a d (u t n) (u t (n+1)) (u t (n+2))) t)
    (hvODE : ∀ n t, t ∈ Set.Ioo 0 T → HasDerivAt (fun s => v s (n+1))
      (ray a d (v t n) (v t (n+1)) (v t (n+2))) t)
    (hur : ∀ n t, t ∈ Set.Icc 0 T → 0 ≤ u t n ∧ u t n ≤ 1)
    (hvr : ∀ n t, t ∈ Set.Icc 0 T → 0 ≤ v t n ∧ v t n ≤ 1)
    (hini : ∀ n, u 0 n ≤ v 0 n) :
    ∀ k n t, k ≤ n → t ∈ Set.Icc 0 T →
      Real.exp ((3*d+1)*t)*(u t n-v t n) ≤
        seriesBound (Real.exp ((3*d+1)*T)) (3*d+2) k t := by
  let K := 3*d+1
  let M := 3*d+2
  let C := Real.exp (K*T)
  let z : ℝ → ℕ → ℝ := fun t n => Real.exp (K*t)*(u t n-v t n)
  have hK : 0 ≤ K := by dsimp [K]; linarith
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hzc : ∀ n, ContinuousOn (fun t => z t n) (Set.Icc 0 T) := by
    intro n
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((huc n).sub (hvc n))
  have hiter : ∀ k n t, k ≤ n → t ∈ Set.Icc 0 T → z t n ≤ seriesBound C M k t := by
    intro k
    induction k with
    | zero =>
      intro n t _ ht
      have hw : u t n-v t n ≤ 1 := by linarith [(hur n t ht).2, (hvr n t ht).1]
      have he := mul_le_mul_of_nonneg_left hw (Real.exp_pos (K*t)).le
      have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK)
      simpa [z, seriesBound, C] using he.trans (by simpa using hm)
    | succ k ih =>
      intro n t hn ht
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hm : k ≤ m := by omega
      let B := seriesBound C M k
      have hB : ∀ s ∈ Set.Icc 0 T, 0 ≤ B s := by
        intro s hs
        exact mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos (K*T)).le
          (pow_nonneg hM k)) (by positivity)) (pow_nonneg hs.1 k)
      have hder : ∀ s ∈ Set.Ioo 0 T, HasDerivAt (fun p => z p (m+1))
          (Real.exp (K*s)*(ray a d (u s m) (u s (m+1)) (u s (m+2))-
            ray a d (v s m) (v s (m+1)) (v s (m+2))+K*(u s (m+1)-v s (m+1)))) s := by
        intro s hs
        have he := (Real.hasDerivAt_exp (K*s)).comp s ((hasDerivAt_id s).const_mul K)
        convert he.mul ((huODE m s hs).sub (hvODE m s hs)) using 1 <;>
          (try funext p) <;> (try dsimp [z, id]) <;> ring
      have hdz : ∀ s ∈ Set.Ioo 0 T,
          Real.exp (K*s)*(ray a d (u s m) (u s (m+1)) (u s (m+2))-
            ray a d (v s m) (v s (m+1)) (v s (m+2))+K*(u s (m+1)-v s (m+1))) ≤ M*B s := by
        intro s hs
        have hs' : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le⟩
        have he : 0 < Real.exp (K*s) := Real.exp_pos _
        have hb : ∀ j, k ≤ j → u s j-v s j ≤ B s/Real.exp (K*s) := by
          intro j hj
          apply (le_div_iff₀ he).mpr
          simpa only [z, mul_comm] using ih j s hj hs'
        have hr := ray_cooperative_bound ha₀ ha₁ hd (div_nonneg (hB s hs') he.le)
          (hur (m+1) s hs') (hvr (m+1) s hs') (hb m hm)
          (hb (m+1) (by omega)) (hb (m+2) (by omega))
        have hmul := mul_le_mul_of_nonneg_left hr he.le
        have hid : Real.exp (K*s)*((3*d+2)*(B s/Real.exp (K*s)))=M*B s := by
          dsimp [M]; field_simp
        exact hmul.trans_eq hid
      have hanti : AntitoneOn (fun s => z s (m+1)-seriesBound C M (k+1) s)
          (Set.Icc 0 T) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0:ℝ) T)
          ((hzc (m+1)).sub (fun s _ => (seriesBound_derivative C M k s).continuousAt.continuousWithinAt))
        · intro s hs
          rw [interior_Icc] at hs
          exact ((hder s hs).sub (seriesBound_derivative C M k s)).hasDerivWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          exact sub_nonpos.mpr (hdz s hs)
      have hi := hanti (show (0:ℝ) ∈ Set.Icc 0 T from ⟨le_rfl,hT⟩) ht ht.1
      have hz : seriesBound C M (k+1) 0=0 := by simp [seriesBound]
      have hinit : z 0 (m+1) ≤ 0 := by simpa [z] using sub_nonpos.mpr (hini (m+1))
      dsimp only at hi
      rw [hz, sub_zero] at hi
      linarith
  exact hiter

/-- The actual scalar far-field assertion, for any arm and supplied classical
    orbits in [0,1]. The exceptional first ray site and hub need no matching. -/
theorem ray_scalar_far_field {a d T : ℝ} {u : ℝ → Vertex → ℝ} {q : ℝ → ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hd : 0 ≤ d) (hT : 0 ≤ T)
    (hc : ∀ x, ContinuousOn (fun t => u t x) (Set.Icc 0 T))
    (hqc : ContinuousOn q (Set.Icc 0 T))
    (hODE : ∀ x t, t ∈ Set.Ioo 0 T →
      HasDerivAt (fun s => u s x) (residual a d (u t) x) t)
    (hqODE : ∀ t, t ∈ Set.Ioo 0 T → HasDerivAt q (f a (q t)) t)
    (hr : ∀ x t, t ∈ Set.Icc 0 T → 0 ≤ u t x ∧ u t x ≤ 1)
    (hqr : ∀ t, t ∈ Set.Icc 0 T → 0 ≤ q t ∧ q t ≤ 1)
    (j : Arm) (hini : ∀ n, u 0 (.site j n)=q 0) :
    ∀ t ∈ Set.Icc 0 T, Filter.Tendsto (fun n => u t (.site j n))
      Filter.atTop (nhds (q t)) := by
  have hqray : ∀ (_n : ℕ) t, t ∈ Set.Ioo 0 T → HasDerivAt (fun s => q s)
      (ray a d (q t) (q t) (q t)) t := by
    intro n t ht
    convert hqODE t ht using 1 <;> dsimp [ray] <;> ring
  have hlo := ray_locality_one_sided ha₀ ha₁ hd hT
    (fun n => hc (.site j n)) (fun _ => hqc)
    (fun n t ht => hODE (.site j (n+1)) t ht) hqray
    (fun n => hr (.site j n)) (fun _ => hqr) (fun n => (hini n).le)
  have hhi := ray_locality_one_sided ha₀ ha₁ hd hT
    (fun _ => hqc) (fun n => hc (.site j n))
    hqray (fun n t ht => hODE (.site j (n+1)) t ht)
    (fun _ => hqr) (fun n => hr (.site j n)) (fun n => (hini n).ge)
  intro t ht
  let E := Real.exp ((3*d+1)*t)
  let B := fun n => seriesBound (Real.exp ((3*d+1)*T)) (3*d+2) n t/E
  have hB : Filter.Tendsto B Filter.atTop (nhds 0) := by
    simpa [B] using (seriesBound_tendsto (Real.exp ((3*d+1)*T)) (3*d+2) t).div_const E
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub hB)
    (by simpa using tendsto_const_nhds.add hB)
  · intro n
    have h := (le_div_iff₀ (Real.exp_pos ((3*d+1)*t))).mpr
      (show (q t-u t (.site j n))*E ≤ seriesBound (Real.exp ((3*d+1)*T)) (3*d+2) n t by
        simpa [E, mul_comm] using hhi n n t le_rfl ht)
    change q t-B n ≤ u t (.site j n)
    linarith
  · intro n
    have h := (le_div_iff₀ (Real.exp_pos ((3*d+1)*t))).mpr
      (show (u t (.site j n)-q t)*E ≤ seriesBound (Real.exp ((3*d+1)*T)) (3*d+2) n t by
        simpa [E, mul_comm] using hlo n n t le_rfl ht)
    change u t (.site j n) ≤ q t+B n
    linarith

end
end Pinning.Lattice
