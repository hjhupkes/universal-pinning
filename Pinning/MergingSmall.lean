import Pinning.EvolutionApplications
import Pinning.SmallDiffusion

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def mergingUpper (a d : ℝ) : Vertex → ℝ :=
  starProfile 1 (fun n => (a/2)*rho ((1-a/2)*(a-a/2)) d^n) (fun _ => 1)

theorem mergingUpper_properties {a d : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hd : 0 < d) (hsmall : d ≤ a^2/4) :
    IsSupersolution a d (mergingUpper a d) ∧
      (∀ x, 0 ≤ mergingUpper a d x ∧ mergingUpper a d x ≤ 1) ∧
      Filter.Tendsto (fun n => mergingUpper a d (.site .incoming n))
        Filter.atTop (nhds 0) := by
  let b := a/2
  let mu := (1-b)*(a-b)
  let r := rho mu d
  have hb₀ : 0 < b := by dsimp [b]; linarith
  have hb₁ : b < 1 := by dsimp [b]; linarith
  have hba : b ≤ a := by dsimp [b]; linarith
  have hmu : 0 < mu := mul_pos (by linarith) (by dsimp [b]; linarith)
  obtain ⟨hr₀,hr₁,hrec⟩ := rho_spec hmu hd
  have hbound : ∀ n : ℕ, 0 ≤ b*r^n ∧ b*r^n ≤ b := by
    intro n
    exact ⟨mul_nonneg hb₀.le (pow_nonneg hr₀.le n),
      (mul_le_mul_of_nonneg_left (pow_le_one₀ hr₀.le hr₁.le) hb₀.le).trans_eq
        (mul_one b)⟩
  change IsSupersolution a d (starProfile 1 (fun n => b*r^n) (fun _ => 1)) ∧ _
  refine ⟨star_supersolution ?_ ?_ ?_ ?_ ?_, ?_, ?_⟩
  · dsimp [hub,f]
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hb₁.le)]
  · simpa [b] using merging_small_first_site ha₀ ha₁ hd hsmall hr₁.le
  · norm_num [ray,f]
  · intro n
    unfold ray
    rw [geometric_laplacian (ne_of_gt hr₀) hrec]
    exact low_reaction_control hb₁.le hba (hbound (n+1)).1 (hbound (n+1)).2
  · intro n; norm_num [ray,f]
  · apply star_range ⟨zero_le_one,le_rfl⟩
    · intro n; exact ⟨(hbound n).1,(hbound n).2.trans hb₁.le⟩
    · intro n; exact ⟨zero_le_one,le_rfl⟩
  · simpa [mergingUpper,starProfile,b,mu] using (rho_tendsto hmu hd).const_mul b

def mergingLower (a d : ℝ) (x : Vertex) : ℝ := 1-mergingUpper (1-a) d x

theorem mergingLower_properties {a d : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hd : 0 < d) (hsmall : d ≤ (1-a)^2/4) :
    (∀ x, 0 ≤ residual a d (mergingLower a d) x) ∧
      (∀ x, 0 ≤ mergingLower a d x ∧ mergingLower a d x ≤ 1) ∧
      mergingLower a d .junction=0 ∧
      (∀ n, mergingLower a d (.site .out₁ n)=0 ∧
        mergingLower a d (.site .out₂ n)=0) ∧
      0 < mergingLower a d (.site .incoming 0) ∧
      Filter.Tendsto (fun n => mergingLower a d (.site .incoming n))
        Filter.atTop (nhds 1) := by
  obtain ⟨hU,hUr,hlim⟩ := mergingUpper_properties
    (a:=1-a) (by linarith) (by linarith) hd hsmall
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x
    unfold mergingLower
    rw [residual_reflection]
    exact neg_nonneg.mpr (hU x)
  · intro x
    dsimp [mergingLower]
    constructor <;> linarith [(hUr x).1,(hUr x).2]
  · norm_num [mergingLower,mergingUpper,starProfile]
  · intro n; norm_num [mergingLower,mergingUpper,starProfile]
  · norm_num [mergingLower,mergingUpper,starProfile]
    linarith
  · have h := (tendsto_const_nhds (x:=(1:ℝ))).sub hlim
    convert h using 1 <;> norm_num [mergingLower]

theorem merging_small_classical_blocking {a d : ℝ} {u : ℝ → Vertex → ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1) (hd : 0 < d) (hsmall : d ≤ (1-a)^2/4)
    (hc : ∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0))
    (hODE : ∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t)
    (hr : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1)
    (N1 N2 : ℕ) (hinit : u 0=leftPreparation N1 N2) :
    (∀ x t, 0 ≤ t → mergingLower a d x ≤ u t x) ∧
      Filter.Tendsto (tailEnvelope (fun t x => 1-u t x) .incoming)
        Filter.atTop (nhds 0) ∧
      ¬(∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 0)) := by
  obtain ⟨hsub,hLr,hh,hO,hpos,hlim⟩ := mergingLower_properties ha₀ ha₁ hd hsmall
  have hi : ∀ x, mergingLower a d x ≤ u 0 x := by
    intro x
    rw [hinit]
    exact lower_profile_below_left_preparation hLr hh hO N1 N2 x
  have hbound := solution_above_subsolution ha₀.le ha₁.le hd.le hc hODE hr hLr hsub hi
  refine ⟨hbound,?_,?_⟩
  · have hzrange : ∀ x t, 0 ≤ t → 0 ≤ 1-u t x ∧ 1-u t x ≤ 1 := by
      intro x t ht
      constructor <;> linarith [(hr x t ht).1,(hr x t ht).2]
    have hzupper : ∀ x t, 0 ≤ t → 1-u t x ≤ 1-mergingLower a d x := by
      intro x t ht; linarith [hbound x t ht]
    have hzlim := (tendsto_const_nhds (x:=(1:ℝ))).sub hlim
    apply tailEnvelope_tendsto_zero hzrange hzupper
    simpa using hzlim
  · intro hprop
    have hle : mergingLower a d (.site .incoming 0) ≤ 0 :=
      ge_of_tendsto (hprop (.site .incoming 0))
        (Filter.eventually_atTop.2 ⟨0,fun t ht => hbound _ t ht⟩)
    linarith

theorem merging_small_has_blocked_orbit {a d : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1) (hd : 0 < d) (hsmall : d ≤ (1-a)^2/4)
    (N1 N2 : ℕ) :
    ∃ u : ℝ → Vertex → ℝ, u 0=leftPreparation N1 N2 ∧
      (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
      (∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) ∧
      (∀ x t, 0 ≤ t → mergingLower a d x ≤ u t x) ∧
      Filter.Tendsto (tailEnvelope (fun t x => 1-u t x) .incoming)
        Filter.atTop (nhds 0) ∧
      ¬(∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 0)) := by
  have hVr : ∀ x, 0 ≤ leftPreparation N1 N2 x ∧ leftPreparation N1 N2 x ≤ 1 := by
    intro x
    cases x with
    | junction => norm_num [leftPreparation]
    | site j n =>
      cases j with
      | incoming => norm_num [leftPreparation]
      | out₁ => simp only [leftPreparation]; split <;> norm_num
      | out₂ => simp only [leftPreparation]; split <;> norm_num
  obtain ⟨u,hui,hc,hr,hODE⟩ := exists_global_junction_orbit ⟨ha₀.le,ha₁.le⟩ hd.le hVr
  exact ⟨u,hui,hc,hr,hODE,
    merging_small_classical_blocking ha₀ ha₁ hd hsmall hc hODE hr N1 N2 hui⟩

end
end Pinning.Lattice
