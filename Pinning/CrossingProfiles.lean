import Pinning.ParameterStationaryLimits
import Mathlib.Order.Int.LeastGreatest

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem bounded_profiles_subsequence {ι : Type*} [Countable ι] {U : ℕ → ι → ℝ}
    (hr : ∀ m k, 0 ≤ U m k ∧ U m k ≤ 1) :
    ∃ W : ι → ℝ, (∀ k, 0 ≤ W k ∧ W k ≤ 1) ∧
      ∃ phi : ℕ → ℕ, StrictMono phi ∧
        ∀ k, Filter.Tendsto (fun m => U (phi m) k) Filter.atTop (nhds (W k)) := by
  have hc : IsCompact {W : ι → ℝ | ∀ k, W k ∈ Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  obtain ⟨W,hW,phi,hphi,hl⟩ := hc.tendsto_subseq hr
  exact ⟨W,hW,phi,hphi,fun k => tendsto_pi_nhds.mp hl k⟩

theorem antitone_profile_limit {U : ℕ → ℤ → ℝ} {v : ℤ → ℝ}
    (hm : ∀ m, Antitone (U m))
    (hl : ∀ k, Filter.Tendsto (fun m => U m k) Filter.atTop (nhds (v k))) :
    Antitone v := by
  intro k l hkl
  exact le_of_tendsto_of_tendsto (hl l) (hl k) (Filter.Eventually.of_forall (fun m => hm m hkl))

theorem signed_connection_crossing {U : Vertex → ℝ} {theta : ℝ}
    (hI : Filter.Tendsto (fun n => U (.site .incoming n)) Filter.atTop (nhds 1))
    (hO : Filter.Tendsto (fun n => U (.site .out₁ n)) Filter.atTop (nhds 0))
    (hm : Antitone (signedProfile U)) (ht0 : 0 < theta) (ht1 : theta < 1) :
    ∃ k : ℤ, theta ≤ signedProfile U k ∧ signedProfile U (k+1) < theta := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hI.eventually (eventually_gt_nhds ht1))
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp (hO.eventually (eventually_lt_nhds ht0))
  have hi : theta ≤ signedProfile U (-((N+1:ℕ):ℤ)) := (hN N le_rfl).le
  have ho : signedProfile U ((M+1:ℕ):ℤ) < theta := hM M le_rfl
  obtain ⟨k,hk,hmax⟩ := Int.exists_greatest_of_bdd
    (P:=fun k => theta ≤ signedProfile U k) ⟨((M+1:ℕ):ℤ),by
      intro j hj
      by_contra hn
      have hh := hm (le_of_not_ge hn)
      linarith⟩ ⟨_,hi⟩
  refine ⟨k,hk,?_⟩
  by_contra hn
  have h := hmax (k+1) (le_of_not_gt hn)
  omega

/-- If an uncentered profile limit is constant and is not the crossing
    height, the junction eventually leaves every centered stencil. -/
theorem constant_limit_centers_escape {U : ℕ → ℤ → ℝ} {centers : ℕ → ℤ} {r theta : ℝ}
    (hl : ∀ k, Filter.Tendsto (fun m => U m k) Filter.atTop (nhds r)) (hne : r ≠ theta)
    (hc : ∀ m, theta ≤ U m (centers m) ∧ U m (centers m+1) < theta) :
    ∀ j : ℤ, ∀ᶠ m in Filter.atTop, j+centers m ≠ 0 := by
  intro j
  rcases lt_or_gt_of_ne hne with hrt | htr
  · filter_upwards [(hl (-j)).eventually (eventually_lt_nhds hrt)] with m hm
    intro he
    have hk : centers m= -j := by omega
    have h := (hc m).1
    rw [hk] at h
    linarith
  · filter_upwards [(hl (1-j)).eventually (eventually_gt_nhds htr)] with m hm
    intro he
    have hk : centers m+1=1-j := by omega
    have h := (hc m).2
    rw [hk] at h
    linarith

theorem lattice_crossing_nonconstant {a d theta : ℝ} {v : ℤ → ℝ}
    (hs : ∀ k, lineResidual a d v k=0) (hf : f a theta ≠ 0)
    (hc : theta ≤ v 0 ∧ v 1 ≤ theta) : ∃ k l, v k ≠ v l := by
  by_contra hn
  push Not at hn
  have hall : ∀ k, v k=v 0 := fun k => hn k 0
  have he : v 0=theta := by linarith [hall 1]
  have h := hs 0
  simp only [lineResidual,ray,hall,he] at h
  have hz : f a theta=0 := by linarith
  exact hf hz

end
end Pinning.Lattice
