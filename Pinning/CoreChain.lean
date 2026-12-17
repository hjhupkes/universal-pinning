import Pinning.GeometricCore

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def coreChainLeft (C : ℕ → ℝ) (t : ℝ) (j : ℕ) :=
  if j=0 then high ((1-C 0)*t) else C (j-1)
def coreChainRight (C : ℕ → ℝ) (r : ℝ) (m j : ℕ) :=
  if j=2*m then C j*r else C (j+1)
def coreChainStencil (a d : ℝ) (C : ℕ → ℝ) (m : ℕ) (t r : ℝ) (j : ℕ) :=
  if j=m then hub a d (coreChainLeft C t j) (coreChainRight C r m j)
    (coreChainRight C r m j) (C j)
  else ray a d (coreChainLeft C t j) (C j) (coreChainRight C r m j)

def coreChainGraph (C : ℕ → ℝ) (m : ℕ) (t r : ℝ) : Vertex → ℝ
  | .junction => C m
  | .site .incoming n => if n<m then C (m-1-n) else high ((1-C 0)*t^(n+1-m))
  | .site .out₁ n => if n<m then C (m+n+1) else C (2*m)*r^(n+1-m)
  | .site .out₂ n => if n<m then C (m+n+1) else C (2*m)*r^(n+1-m)

theorem coreChain_hub (a d t r : ℝ) (C : ℕ → ℝ) {m : ℕ} (hm : 0<m) :
    residual a d (coreChainGraph C m t r) .junction = coreChainStencil a d C m t r m := by
  simp [residual,coreChainGraph,coreChainStencil,coreChainLeft,coreChainRight,
    hm,show m≠0 by omega,show m≠2*m by omega]

theorem coreChain_incoming (a d t r : ℝ) (C : ℕ → ℝ) {m n : ℕ}
    (hm : 0<m) (hn : n<m) :
    residual a d (coreChainGraph C m t r) (.site .incoming n) =
      coreChainStencil a d C m t r (m-1-n) := by
  cases n with
  | zero =>
    by_cases h1 : m=1
    · subst m
      simp [residual,coreChainGraph,coreChainStencil,coreChainLeft,coreChainRight,ray,high]
      first | (left; ring) | ring
    · have hm1 : 1<m := by omega
      simp [residual,coreChainGraph,coreChainStencil,coreChainLeft,coreChainRight,
        hm,hm1,show m-1≠m by omega,show m-1≠0 by omega,
        show m-1≠2*m by omega,show m-1+1=m by omega,ray]
      first | (left; ring) | ring
  | succ n =>
    have hn₀ : n<m := by omega
    have hjm : m-1-(n+1)≠m := by omega
    have hj2 : m-1-(n+1)≠2*m := by omega
    have hjplus : m-1-(n+1)+1=m-1-n := by omega
    by_cases hnext : n+2<m
    · have hj₀ : m-1-(n+1)≠0 := by omega
      have hjminus : m-1-(n+1)-1=m-1-(n+2) := by omega
      simp [residual,coreChainGraph,coreChainStencil,coreChainLeft,coreChainRight,
        hn,hn₀,hnext,hjm,hj2,hjplus,hj₀,hjminus,ray]
      first | (left; ring) | ring
    · have heq : n+2=m := by omega
      have hj₀ : m-1-(n+1)=0 := by omega
      have hprev : m-1-n=1 := by omega
      simp [residual,coreChainGraph,coreChainStencil,coreChainLeft,coreChainRight,
        hn,hn₀,hnext,hjm,hj2,hj₀,hprev,heq,show m≠0 by omega,show 0≠m by omega,ray]
      first | (left; ring) | ring

theorem coreChain_outgoing (a d t r : ℝ) (C : ℕ → ℝ) {m n : ℕ}
    (hm : 0<m) (hn : n<m) :
    residual a d (coreChainGraph C m t r) (.site .out₁ n) =
      coreChainStencil a d C m t r (m+n+1) := by
  cases n with
  | zero =>
    by_cases h1 : m=1
    · subst m
      simp [residual,coreChainGraph,coreChainStencil,coreChainLeft,coreChainRight]
    · have hm1 : 1<m := by omega
      simp [residual,coreChainGraph,coreChainStencil,coreChainLeft,coreChainRight,
        hm,hm1,show m+1≠m by omega,show m+1≠0 by omega,show m+1≠2*m by omega]
  | succ n =>
    have hn₀ : n<m := by omega
    have hjm : m+(n+1)+1≠m := by omega
    have hj₀ : m+(n+1)+1≠0 := by omega
    have hjminus : m+(n+1)+1-1=m+n+1 := by omega
    by_cases hnext : n+2<m
    · have hj2 : m+(n+1)+1≠2*m := by omega
      simp [residual,coreChainGraph,coreChainStencil,coreChainLeft,coreChainRight,
        hn,hn₀,hnext,hjm,hj2,hj₀,hjminus,show m+(n+2)≠2*m by omega,Nat.add_assoc]
    · have heq : n+2=m := by omega
      have hj2 : m+(n+1)+1=2*m := by omega
      simp [residual,coreChainGraph,coreChainStencil,coreChainLeft,coreChainRight,
        hn,hn₀,hnext,hjm,hj2,hj₀,hjminus,heq,show m≠0 by omega,
        show 2*m≠m by omega,show 2*m-1=m+(n+1) by omega,Nat.add_assoc]

theorem coreChain_high_tail (C : ℕ → ℝ) (t r : ℝ) {m : ℕ} (hm : 0<m) (k : ℕ) :
    coreChainGraph C m t r (.site .incoming (m-1+k))=high ((1-C 0)*t^k) := by
  cases k with
  | zero => simp [coreChainGraph,show m-1<m by omega,high]
  | succ k =>
    have hn : ¬m-1+(k+1)<m := by omega
    have he : m-1+(k+1)+1-m=k+1 := by omega
    simp [coreChainGraph,hn,he]

theorem coreChain_low_tail (C : ℕ → ℝ) (t r : ℝ) {m : ℕ} (hm : 0<m) (k : ℕ) :
    coreChainGraph C m t r (.site .out₁ (m-1+k))=C (2*m)*r^k := by
  cases k with
  | zero =>
    simp [coreChainGraph,show m-1<m by omega,show m+(m-1)+1=2*m by omega]
  | succ k =>
    have hn : ¬m-1+(k+1)<m := by omega
    have he : m-1+(k+1)+1-m=k+1 := by omega
    simp [coreChainGraph,hn,he]

theorem coreChain_barrier {a d t r : ℝ} {C : ℕ → ℝ} {m : ℕ} (hm : 0<m)
    (ha₀ : 0≤a) (ha₁ : a≤1) (ht₀ : 0<t) (ht₁ : t<1) (hr₀ : 0<r) (hr₁ : r<1)
    (hmuI : 1-a ≤ d*(t+t⁻¹-2)) (hmuO : d*(r+r⁻¹-2)+(1+a)*C (2*m) ≤ a)
    (hCr : ∀ j, j≤2*m → 0≤C j ∧ C j≤1)
    (hcore : ∀ j, j≤2*m → coreChainStencil a d C m t r j ≤ 0) :
    IsConnectionBarrier a d (coreChainGraph C m t r) := by
  apply geometric_core_barrier ha₀ ha₁ ht₀ ht₁ hr₀ hr₁
    (v:=1-C 0) (w:=C (2*m)) (NI:=m-1) (NO:=m-1)
  · linarith [(hCr 0 (by omega)).2]
  · linarith [(hCr 0 (by omega)).1]
  · exact (hCr (2*m) le_rfl).1
  · exact (hCr (2*m) le_rfl).2
  · exact hmuI
  · exact hmuO
  · exact coreChain_high_tail C t r hm
  · exact coreChain_low_tail C t r hm
  · intro n; rfl
  · exact hCr m (by omega)
  · intro n hn
    simpa only [coreChainGraph,if_pos (show n<m by omega)] using hCr (m-1-n) (by omega)
  · intro n hn
    simpa only [coreChainGraph,if_pos (show n<m by omega)] using hCr (m+n+1) (by omega)
  · rw [coreChain_hub a d t r C hm]; exact hcore m (by omega)
  · intro n hn
    rw [coreChain_incoming a d t r C hm (by omega)]
    exact hcore (m-1-n) (by omega)
  · intro n hn
    rw [coreChain_outgoing a d t r C hm (by omega)]
    exact hcore (m+n+1) (by omega)

end
end Pinning.Lattice
