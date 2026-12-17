import Pinning.Graph

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem shift_reaction {a c u e : ℝ} (ha : a ≤ 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (he : 0 ≤ e) (hgap : 3*e ≤ a-c) (hea : 4*e ≤ a) (heone : 4*e ≤ 1-a) :
    f a (u+e) ≤ f c u := by
  have hw := weight_nonneg hu₀ hu₁
  have hm := mul_nonneg (show 0 ≤ a-c-3*e by linarith) hw
  have h₁ := mul_nonneg (show 0 ≤ a-4*e by linarith) (sub_nonneg.mpr hu₁)
  have h₂ := mul_nonneg (show 0 ≤ 1-a-4*e by linarith) hu₀
  have h₃ := mul_nonneg he (show 0 ≤ (a-4*e)*(1-u)+(1-a-4*e)*u by linarith)
  have h₄ := mul_nonneg (sq_nonneg e) (show 0 ≤ 1-a+3*u by linarith)
  have h₅ : 0 ≤ e^3 := pow_nonneg he 3
  dsimp [f, weight] at *
  nlinarith

theorem lifted_ray {a c d l u r e : ℝ} (hd : 0 ≤ d)
    (hreact : f a (u+e) ≤ f c u) (hres : ray c d l u r ≤ 0) :
    ray a d (min 1 (l+e)) (min 1 (u+e)) (min 1 (r+e)) ≤ 0 := by
  by_cases hmid : u+e ≤ 1
  · rw [min_eq_right hmid]
    have h₁ := min_le_right (1:ℝ) (l+e)
    have h₂ := min_le_right (1:ℝ) (r+e)
    have hlap := mul_nonneg hd (show 0 ≤ l+e-min 1 (l+e)+r+e-min 1 (r+e) by linarith)
    dsimp [ray] at *
    nlinarith
  · rw [min_eq_left (le_of_not_ge hmid)]
    have h₁ := min_le_left (1:ℝ) (l+e)
    have h₂ := min_le_left (1:ℝ) (r+e)
    have hlap := mul_nonpos_of_nonneg_of_nonpos hd
      (show min 1 (l+e)-2*1+min 1 (r+e) ≤ 0 by linarith)
    simpa [ray, f] using hlap

theorem lifted_hub {a c d i o₁ o₂ u e : ℝ} (hd : 0 ≤ d)
    (hreact : f a (u+e) ≤ f c u) (hres : hub c d i o₁ o₂ u ≤ 0) :
    hub a d (min 1 (i+e)) (min 1 (o₁+e)) (min 1 (o₂+e)) (min 1 (u+e)) ≤ 0 := by
  by_cases hmid : u+e ≤ 1
  · rw [min_eq_right hmid]
    have h₁ := min_le_right (1:ℝ) (i+e)
    have h₂ := min_le_right (1:ℝ) (o₁+e)
    have h₃ := min_le_right (1:ℝ) (o₂+e)
    have hlap := mul_nonneg hd (show 0 ≤
      i+e-min 1 (i+e)+o₁+e-min 1 (o₁+e)+o₂+e-min 1 (o₂+e) by linarith)
    dsimp [hub] at *
    nlinarith
  · rw [min_eq_left (le_of_not_ge hmid)]
    have h₁ := min_le_left (1:ℝ) (i+e)
    have h₂ := min_le_left (1:ℝ) (o₁+e)
    have h₃ := min_le_left (1:ℝ) (o₂+e)
    have hlap := mul_nonpos_of_nonneg_of_nonpos hd
      (show min 1 (i+e)+min 1 (o₁+e)+min 1 (o₂+e)-3*1 ≤ 0 by linarith)
    simpa [hub, f] using hlap

def lift (U : Vertex → ℝ) (e : ℝ) (x : Vertex) := min 1 (U x+e)

theorem lifting_supersolution {a c d e : ℝ} {U : Vertex → ℝ}
    (ha : a ≤ 1) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hgap : 3*e ≤ a-c) (hea : 4*e ≤ a) (heone : 4*e ≤ 1-a)
    (hU : IsSupersolution c d U) (hrange : ∀ x, 0 ≤ U x ∧ U x ≤ 1) :
    IsSupersolution a d (lift U e) := by
  intro x
  have hs := shift_reaction ha (hrange x).1 (hrange x).2 he hgap hea heone
  cases x with
  | junction => exact lifted_hub hd hs (hU .junction)
  | site j n =>
    cases n with
    | zero => exact lifted_ray hd hs (hU (.site j 0))
    | succ n => exact lifted_ray hd hs (hU (.site j (n+1)))

/-- Full lifting lemma: global supersolution, range, incoming saturation and outgoing limits. -/
theorem lifting_lemma {a c d : ℝ} {U : Vertex → ℝ} (hc : 0 < c) (hca : c<a)
    (ha : a<1) (hd : 0<d) (hU : IsConnectionBarrier c d U) :
    ∃ e₀ : ℝ, 0<e₀ ∧ ∀ e : ℝ, 0<e → e≤e₀ →
      IsSupersolution a d (lift U e) ∧ (∀ x, 0≤lift U e x ∧ lift U e x≤1) ∧
      (∃ N : ℕ, ∀ n≥N, lift U e (.site .incoming n)=1) ∧
      Filter.Tendsto (fun n => lift U e (.site .out₁ n)) Filter.atTop (nhds e) ∧
      Filter.Tendsto (fun n => lift U e (.site .out₂ n)) Filter.atTop (nhds e) := by
  let e₀ := min ((a-c)/3) (min (a/4) ((1-a)/4))
  have ha₀ : 0<a := lt_trans hc hca
  have he₀ : 0<e₀ := by dsimp [e₀]; positivity
  refine ⟨e₀, he₀, ?_⟩
  intro e he hemax
  have hgap : 3*e≤a-c := by have := hemax.trans (min_le_left _ _); dsimp [e₀] at *; linarith
  have heamin : e≤a/4 := hemax.trans ((min_le_right _ _).trans (min_le_left _ _))
  have heonemin : e≤(1-a)/4 := hemax.trans ((min_le_right _ _).trans (min_le_right _ _))
  have he₁ : e≤1 := by linarith
  refine ⟨lifting_supersolution ha.le hd.le he.le hgap (by linarith) (by linarith)
    hU.1 hU.2.1, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨le_min (by norm_num) (by linarith [(hU.2.1 x).1]), min_le_left _ _⟩
  · have hev := (tendsto_order.mp hU.2.2.1).1 (1-e) (by linarith)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    refine ⟨N, fun n hn => ?_⟩
    exact min_eq_left (by linarith [hN n hn])
  · have hcst : Filter.Tendsto (fun _ : ℕ => (1:ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
    have h := hcst.min (hU.2.2.2.1.add_const e)
    simpa only [lift, zero_add, min_eq_right he₁] using h
  · have hcst : Filter.Tendsto (fun _ : ℕ => (1:ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
    have h := hcst.min (hU.2.2.2.2.add_const e)
    simpa only [lift, zero_add, min_eq_right he₁] using h

end
end Pinning.Lattice
