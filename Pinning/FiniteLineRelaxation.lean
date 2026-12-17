import Pinning.LineRelaxation
import Mathlib.Data.Finset.Max

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def lineRelaxIter (a d t : ℝ) (v : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => v
  | n+1 => lineRelax a d t (lineRelaxIter a d t v n)

theorem line_relax_iter_properties {a d t : ℝ} {v : ℤ → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (ht : 0 < t)
    (htop : t*(2*d+1) ≤ 1) (hv : ∀ k, 0 ≤ v k ∧ v k ≤ 1)
    (hs : ∀ k, 0 ≤ lineResidual a d v k) (n : ℕ) :
    (∀ k, 0 ≤ lineRelaxIter a d t v n k ∧ lineRelaxIter a d t v n k ≤ 1) ∧
    (∀ k, 0 ≤ lineResidual a d (lineRelaxIter a d t v n) k) ∧
    (∀ k, v k ≤ lineRelaxIter a d t v n k) := by
  induction n with
  | zero => exact ⟨hv,hs,fun _ => le_rfl⟩
  | succ n ih =>
    refine ⟨line_relax_bounds ha hd ht.le htop ih.1,
      line_relax_subsolution ha hd ht htop ih.1 ih.2.1,?_⟩
    intro k
    exact (ih.2.2 k).trans (line_subsolution_below_relax ht.le ih.2.1 k)

theorem line_relax_iter_antitone {a d t : ℝ} {v : ℤ → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (ht : 0 < t)
    (htop : t*(2*d+1) ≤ 1) (hv : ∀ k, 0 ≤ v k ∧ v k ≤ 1)
    (hs : ∀ k, 0 ≤ lineResidual a d v k) (hm : Antitone v) (n : ℕ) :
    Antitone (lineRelaxIter a d t v n) := by
  induction n with
  | zero => exact hm
  | succ n ih =>
    exact line_relax_antitone ha hd ht.le htop
      (line_relax_iter_properties ha hd ht htop hv hs n).1 ih

theorem line_relax_iter_strict_residual {a d t : ℝ} {v : ℤ → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 < d) (ht : 0 < t)
    (htop : t*(2*d+1) < 1) (hv : ∀ k, 0 ≤ v k ∧ v k ≤ 1)
    (hs : ∀ k, 0 ≤ lineResidual a d v k) {i : ℤ}
    (hi : 0 < lineResidual a d v i) (n : ℕ) :
    ∀ k : ℤ, i-(n:ℤ) ≤ k → k ≤ i+(n:ℤ) →
      0 < lineResidual a d (lineRelaxIter a d t v n) k := by
  induction n with
  | zero =>
    intro k hk hk'
    have he : k=i := by omega
    simpa [lineRelaxIter,he] using hi
  | succ n ih =>
    intro k hk hk'
    have hr := line_relax_iter_properties ha hd.le ht htop.le hv hs n
    apply line_relax_strict_residual ha hd ht htop hr.1 hr.2.1 k
    by_cases hl : k < i-(n:ℤ)
    · exact Or.inr (Or.inr (ih (k+1) (by omega) (by omega)))
    · by_cases hh : i+(n:ℤ) < k
      · exact Or.inl (ih (k-1) (by omega) (by omega))
      · exact Or.inr (Or.inl (ih k (by omega) (by omega)))

theorem line_residual_upper_bound {a d : ℝ} {v : ℤ → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (hv : ∀ k, 0 ≤ v k ∧ v k ≤ 1) (k : ℤ) :
    lineResidual a d v k ≤ 2*d+1 := by
  have hf := (cubic_secant_bounds ha.1 ha.2 (u:=0) (by norm_num) (hv k).2 (hv k).1).2
  have hf' : f a (v k) ≤ v k := by simpa only [f,zero_mul,sub_zero] using hf
  have hdiff : v (k-1)-2*v k+v (k+1) ≤ 2 := by
    linarith [(hv (k-1)).2,(hv (k+1)).2,(hv k).1]
  have h := mul_le_mul_of_nonneg_left hdiff hd
  dsimp [lineResidual,ray]
  linarith [(hv k).2]

theorem line_relax_iter_distance_bound {a d t : ℝ} {v : ℤ → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (ht : 0 < t)
    (htop : t*(2*d+1) ≤ 1) (hv : ∀ k, 0 ≤ v k ∧ v k ≤ 1)
    (hs : ∀ k, 0 ≤ lineResidual a d v k) (n : ℕ) :
    ∀ k, lineRelaxIter a d t v n k-v k ≤ (n:ℝ)*t*(2*d+1) := by
  induction n with
  | zero => intro k; simp [lineRelaxIter]
  | succ n ih =>
    intro k
    have hr := line_relax_iter_properties ha hd ht htop hv hs n
    have h := mul_le_mul_of_nonneg_left (line_residual_upper_bound ha hd hr.1 k) ht.le
    dsimp [lineRelaxIter,lineRelax]
    push_cast
    nlinarith [ih k]

theorem line_relax_iter_endpoint_limits {a d t : ℝ} {v : ℤ → ℝ}
    (hl : Filter.Tendsto v Filter.atBot (nhds 1))
    (hr : Filter.Tendsto v Filter.atTop (nhds 0)) (n : ℕ) :
    Filter.Tendsto (lineRelaxIter a d t v n) Filter.atBot (nhds 1) ∧
    Filter.Tendsto (lineRelaxIter a d t v n) Filter.atTop (nhds 0) := by
  induction n with
  | zero => exact ⟨hl,hr⟩
  | succ n ih =>
    have hbm : Filter.Tendsto (fun k : ℤ => k-1) Filter.atBot Filter.atBot := by
      apply Filter.tendsto_atBot.mpr
      intro b
      exact Filter.eventually_atBot.mpr ⟨b+1,fun k hk => by omega⟩
    have hbp : Filter.Tendsto (fun k : ℤ => k+1) Filter.atBot Filter.atBot := by
      apply Filter.tendsto_atBot.mpr
      intro b
      exact Filter.eventually_atBot.mpr ⟨b-1,fun k hk => by omega⟩
    have htm : Filter.Tendsto (fun k : ℤ => k-1) Filter.atTop Filter.atTop := by
      apply Filter.tendsto_atTop.mpr
      intro b
      exact Filter.eventually_atTop.mpr ⟨b+1,fun k hk => by omega⟩
    have htp : Filter.Tendsto (fun k : ℤ => k+1) Filter.atTop Filter.atTop := by
      apply Filter.tendsto_atTop.mpr
      intro b
      exact Filter.eventually_atTop.mpr ⟨b-1,fun k hk => by omega⟩
    constructor
    · simpa [lineRelaxIter,f] using line_relax_tendsto (a:=a) (d:=d) (t:=t)
        ih.1 (ih.1.comp hbm) (ih.1.comp hbp)
    · simpa [lineRelaxIter,f] using line_relax_tendsto (a:=a) (d:=d) (t:=t)
        ih.2 (ih.2.comp htm) (ih.2.comp htp)

/-- Strictness can be spread over any prescribed finite core, while changing
    the profile by arbitrarily little uniformly on the whole lattice. -/
theorem finite_core_strictification {a d delta : ℝ} {v : ℤ → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 < d) (hdelta : 0 < delta)
    (hv : ∀ k, 0 ≤ v k ∧ v k ≤ 1) (hs : ∀ k, 0 ≤ lineResidual a d v k)
    (hm : Antitone v) (hl : Filter.Tendsto v Filter.atBot (nhds 1))
    (hr : Filter.Tendsto v Filter.atTop (nhds 0))
    (hi : ∃ i, 0 < lineResidual a d v i) (K : Finset ℤ) :
    ∃ p : ℤ → ℝ, (∀ k, 0 ≤ p k ∧ p k ≤ 1) ∧ Antitone p ∧
      (∀ k, 0 ≤ lineResidual a d p k) ∧
      Filter.Tendsto p Filter.atBot (nhds 1) ∧ Filter.Tendsto p Filter.atTop (nhds 0) ∧
      (∀ k, v k ≤ p k ∧ p k-v k < delta) ∧
      (∀ k ∈ K, 0 < lineResidual a d p k) := by
  classical
  obtain ⟨i,hi⟩ := hi
  let N : ℕ := K.sup (fun k => (k-i).natAbs)
  let B : ℝ := 2*d+1
  have hB : 0 < B := by dsimp [B]; linarith
  let t : ℝ := min (1/(2*B)) (delta/(2*((N:ℝ)+1)*B))
  have ht : 0 < t := lt_min (div_pos zero_lt_one (by positivity))
    (div_pos hdelta (by positivity))
  have htB : t*B ≤ 1/2 := by
    have h := min_le_left (1/(2*B)) (delta/(2*((N:ℝ)+1)*B))
    change t ≤ 1/(2*B) at h
    have h' := (le_div_iff₀ (show 0 < 2*B by positivity)).mp h
    nlinarith
  have htop : t*(2*d+1) < 1 := by change t*B < 1; linarith
  have hdist : (N:ℝ)*t*B < delta := by
    have h := min_le_right (1/(2*B)) (delta/(2*((N:ℝ)+1)*B))
    change t ≤ delta/(2*((N:ℝ)+1)*B) at h
    have h' := (le_div_iff₀ (show 0 < 2*((N:ℝ)+1)*B by positivity)).mp h
    have hpos := mul_pos ht hB
    nlinarith
  have hprop := line_relax_iter_properties ha hd.le ht htop.le hv hs N
  have hlim := line_relax_iter_endpoint_limits (a:=a) (d:=d) (t:=t) hl hr N
  refine ⟨lineRelaxIter a d t v N,hprop.1,
    line_relax_iter_antitone ha hd.le ht htop.le hv hs hm N,hprop.2.1,hlim.1,hlim.2,
    fun k => ⟨hprop.2.2 k,(line_relax_iter_distance_bound ha hd.le ht htop.le hv hs N k).trans_lt hdist⟩,?_⟩
  intro k hk
  have hki : (k-i).natAbs ≤ N := Finset.le_sup (f:=fun k => (k-i).natAbs) hk
  have hh : -(N:ℤ) ≤ k-i ∧ k-i ≤ (N:ℤ) := by
    have habs : |k-i| ≤ (N:ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hki
    exact abs_le.mp habs
  exact line_relax_iter_strict_residual ha hd ht htop hv hs hi N k (by omega) (by omega)

end
end Pinning.Lattice
