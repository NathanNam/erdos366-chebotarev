import ChainFence

/-! Execute a finite refinement with one fixed order on the columns.
The checks on the schedule involve only indices. The same full matrix
serves every order assignment and every positive level. -/
namespace Global366.SlotEnergy.Component.Chain
open Matrix TwoLines
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]

structure Act (I : Type) where
  i : I
  j : I
  d : I
  m : Move

def Valid : List I → List (Act I) → Prop
  | _, [] => True
  | l, z::zs => z.i ≤ z.d ∧ z.d < z.j ∧ Along l z.j z.i ∧ Valid (z.d::l) zs

def boundaries : List I → List (Act I) → List I
  | l, [] => l
  | l, z::zs => boundaries (z.d::l) zs

def orders : (I → ℕ) → List (Act I) → (I → ℕ)
  | o, [] => o
  | o, z::zs => orders (move o z.i z.j) zs

def rows : Matrix I I K → List (Act I) → Matrix I I K
  | M, [] => M
  | M, z::zs => rows (M * gate z.i z.j (old K z.m)) zs

def full (K : Type) [Field K] (zs : List (Act I)) : Matrix I I K :=
  rows 1 zs

variable {M : Matrix I I K} {q o : I → ℕ} {σ : K →+* ℂ}

theorem advance {i j d : I} {l : List I}
    (D : Cert M q o σ) (hc : Clean l (D.C*M)) (hi : i ≤ d) (hj : d < j)
    (h : Along l j i) (m : Move) :
    ∃ G : Cert (M * gate i j (old K m)) q (move o i j) σ,
      Clean (d::l) (G.C * (M * gate i j (old K m))) := by
  let E := stepCert σ o i j (hi.trans_lt hj) m
  have hs : Clean (d::l) (E.C * (D.C*M) * gate i j (old K m)) :=
    split_clean hi hj h hc m (o i) (o j)
  refine ⟨D.compose E (fun r s he => hs r s (along_le _ he)),?_⟩
  change Clean (d::l) (E.C * D.C * (M * gate i j (old K m)))
  simpa only [Matrix.mul_assoc] using hs

theorem run (zs : List (Act I)) {l : List I} (hv : Valid l zs)
    (D : Cert M q o σ) (hc : Clean l (D.C*M)) :
    ∃ G : Cert (rows M zs) q (orders o zs) σ, Clean (boundaries l zs) (G.C * rows M zs) := by
  induction zs generalizing M o l with
  | nil => exact ⟨D,hc⟩
  | cons z zs ih =>
    obtain ⟨hi,hj,h,hv'⟩ := (show z.i ≤ z.d ∧ z.d < z.j ∧ Along l z.j z.i ∧
      Valid (z.d::l) zs from hv)
    obtain ⟨G,hg⟩ := advance D hc hi hj h z.m
    exact ih hv' G hg

theorem certificate (σ : K →+* ℂ) (q : I → ℕ) (zs : List (Act I)) (hv : Valid [] zs) :
    ∃ D : Cert (full K zs) q (orders q zs) σ,
      Clean (boundaries [] zs) (D.C * full K zs) := by
  apply run zs hv (start σ q)
  intro r s _
  change ((1 : Matrix I I K)*(1 : Matrix I I K)) r s = _
  rw [one_mul,Matrix.one_apply]

end
end Global366.SlotEnergy.Component.Chain
open Global366.SlotEnergy.Component.Chain
#print axioms advance
#print axioms run
#print axioms certificate
