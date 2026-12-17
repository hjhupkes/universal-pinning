import Pinning.RationalCoreChecks

set_option autoImplicit false
namespace Pinning.Lattice

def coreNodeSpec (lo hi : ℤ) (m : ℕ) (r : ℤ) (j : ℕ) (previous : ℤ)
    (xs : List ℤ) (n : ℕ) : Prop :=
  let value := xs.getD n 0
  let left := if n=0 then previous else coreRatioScale*xs.getD (n-1) 0
  let right := if n+1<xs.length then coreRatioScale*xs.getD (n+1) 0 else value*r
  let degree : ℤ := if j+n=m then 2 else 1
  let lap := left+degree*right-(degree+1)*coreRatioScale*value
  0<value ∧ value<coreValueScale ∧ coreNumerator lo lap value ≤ 0 ∧ coreNumerator hi lap value ≤ 0

theorem coreNodeChecks_sound {lo hi r : ℤ} {m : ℕ} {xs : List ℤ} :
    ∀ (j : ℕ) (previous : ℤ), coreNodeChecks lo hi m r j previous xs = true →
      ∀ n, n<xs.length → coreNodeSpec lo hi m r j previous xs n := by
  induction xs with
  | nil => intro j previous h n hn; simp at hn
  | cons value rest ih =>
    intro j previous h n hn
    have hh := Bool.and_eq_true_iff.mp h
    have hhead := of_decide_eq_true hh.1
    cases n with
    | zero =>
      cases rest with
      | nil => simpa [coreNodeSpec,List.getD] using hhead
      | cons next tail => simpa [coreNodeSpec,List.getD] using hhead
    | succ n =>
      have hn' : n<rest.length := by simpa using hn
      have hrec := ih (j+1) (coreRatioScale*value) hh.2 n hn'
      cases n with
      | zero => simpa [coreNodeSpec,List.getD,Nat.add_assoc,Nat.lt_iff_add_one_le] using hrec
      | succ n =>
        have hp : (value::rest).getD (n+1+1-1) 0=rest.getD n 0 := by simp
        have hp' : (value::rest).getD (n+1) 0=rest.getD n 0 := by simp
        have hv : (value::rest).getD (n+1+1) 0=rest.getD (n+1) 0 := by simp
        have hnxt : (value::rest).getD (n+1+1+1) 0=rest.getD (n+1+1) 0 := by simp
        have hcond : (n+1+1+1<(value::rest).length) ↔ n+1+1<rest.length := by
          simp only [List.length_cons]; omega
        have hdeg : j+(n+1+1)=j+1+(n+1) := by omega
        dsimp only [coreNodeSpec] at hrec ⊢
        simpa only [hp,hp',hv,hnxt,hcond,hdeg,ite_false,
          show (n+1+1=0)=False by simp,show (n+1=0)=False by simp,
          Nat.add_sub_cancel] using hrec

theorem rationalCoreAccepts_nodes {c : RationalCoreCell} (h : rationalCoreAccepts c = true) :
    ∀ n, n<c.core.length → coreNodeSpec c.lo c.hi c.m c.r 0
      (coreValueScale*coreRatioScale-(coreValueScale-c.core.getD 0 0)*c.t) c.core n :=
  coreNodeChecks_sound 0 _ (Bool.and_eq_true_iff.mp h).2

def rationalCoreCover : ℤ → ℤ → List RationalCoreCell → Bool
  | start, finish, [] => decide (finish ≤ start)
  | start, finish, cell::rest =>
    decide (cell.lo ≤ start ∧ start ≤ cell.hi) && rationalCoreCover cell.hi finish rest

noncomputable section

theorem core_affine_reserve_between {lo hi d lap value : ℝ}
    (hlo : lo ≤ d) (hhi : d ≤ hi)
    (hleft : lo*lap+f (2/5) value ≤ -(3/1000)*weight value)
    (hright : hi*lap+f (2/5) value ≤ -(3/1000)*weight value) :
    d*lap+f (2/5) value ≤ -(3/1000)*weight value := by
  by_cases hlap : 0 ≤ lap
  · linarith [mul_le_mul_of_nonneg_right hhi hlap]
  · have h := mul_le_mul_of_nonpos_right hlo (le_of_not_ge hlap)
    linarith

theorem coreNumerator_interval_sound {lo hi lap value : ℤ} {d : ℝ}
    (hdlo : (lo:ℝ)/(coreDiffusionScale:ℝ) ≤ d)
    (hdhi : d ≤ (hi:ℝ)/(coreDiffusionScale:ℝ))
    (hlo : coreNumerator lo lap value ≤ 0) (hhi : coreNumerator hi lap value ≤ 0) :
    d*((lap:ℝ)/((coreValueScale:ℝ)*(coreRatioScale:ℝ)))+
      f (2/5) ((value:ℝ)/(coreValueScale:ℝ)) ≤
        -(3/1000)*weight ((value:ℝ)/(coreValueScale:ℝ)) :=
  core_affine_reserve_between hdlo hdhi (coreNumerator_sound lo lap value hlo)
    (coreNumerator_sound hi lap value hhi)

theorem rationalCoreCover_sound {start finish : ℤ} {cells : List RationalCoreCell}
    (h : rationalCoreCover start finish cells = true) {d : ℝ}
    (hdlo : (start:ℝ)/(coreDiffusionScale:ℝ) < d)
    (hdhi : d ≤ (finish:ℝ)/(coreDiffusionScale:ℝ)) :
    ∃ c ∈ cells, (c.lo:ℝ)/(coreDiffusionScale:ℝ) ≤ d ∧
      d ≤ (c.hi:ℝ)/(coreDiffusionScale:ℝ) := by
  induction cells generalizing start with
  | nil =>
    have he : finish ≤ start := of_decide_eq_true h
    have he' : (finish:ℝ) ≤ (start:ℝ) := by exact_mod_cast he
    have heq := div_le_div_of_nonneg_right he' core_scales_positive.2.2.le
    linarith
  | cons c rest ih =>
    have hh := Bool.and_eq_true_iff.mp h
    have hs : c.lo ≤ start ∧ start ≤ c.hi := of_decide_eq_true hh.1
    by_cases hc : d ≤ (c.hi:ℝ)/(coreDiffusionScale:ℝ)
    · refine ⟨c,List.mem_cons_self,?_,hc⟩
      have he : (c.lo:ℝ) ≤ (start:ℝ) := by exact_mod_cast hs.1
      exact (div_le_div_of_nonneg_right he core_scales_positive.2.2.le).trans hdlo.le
    · obtain ⟨c',hmem,hlo,hhi⟩ := ih hh.2 (lt_of_not_ge hc)
      exact ⟨c',List.mem_cons_of_mem _ hmem,hlo,hhi⟩

end
end Pinning.Lattice
