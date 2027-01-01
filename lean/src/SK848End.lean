import SK847End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset Matrix Erdos366.Chain Erdos366.Noise
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000
variable {C : Type} [Fintype C] [DecidableEq C] {F : C → Type}
    [∀ i, Fintype (F i)]
variable [∀ i, DecidableEq (F i)] {I : Type} (b : ∀ i, Link I (F i))
variable (hi : Function.Injective (fun j : Σ i, F i => (b j.1).l j.2))

def join848 : Link I (Σ i, F i) where
  e j := (b j.1).e j.2
  l j := (b j.1).l j.2
  U := blockDiagonal' (fun i => (b i).U)
  L := blockDiagonal' (fun i => (b i).L)
  G := blockDiagonal' (fun i => (b i).G)
  K := blockDiagonal' (fun i => (b i).K)
  gp := positive846 _ (fun i => (b i).gp)
  ks := by
    unfold Matrix.IsSymm
    rw [blockDiagonal'_transpose]
    exact congrArg blockDiagonal' (funext fun i => (b i).ks.eq)
  pd := by
    rw [globalL847]
    exact positive846 _ (fun i => (b i).pd)
  gu := globalU847 b
  gl := by
    rw [globalL847,blockDiagonal'_conjTranspose,← blockDiagonal'_mul]
    exact congrArg blockDiagonal' (funext fun i => (b i).gl)
  hi := hi
  hu := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    by_cases e : i = j
    · subst j
      rw [blockDiagonal'_apply_eq] at h
      exact (b i).hu x y h
    exact (h (blockDiagonal'_apply_ne _ _ _ e)).elim

theorem lower848 (l : (Σ i, F i) → ℝ)
    (hl : ∀ i t r, (b i).L t r ≠ 0 → l ⟨i,r⟩ ≤ l ⟨i,t⟩)
    (t r) (h : (join848 b hi).L t r ≠ 0) : l r ≤ l t := by
  rcases t with ⟨i,x⟩
  rcases r with ⟨j,y⟩
  change blockDiagonal' (fun i => (b i).L) ⟨i,x⟩ ⟨j,y⟩ ≠ 0 at h
  by_cases e : i = j
  · subst j
    rw [blockDiagonal'_apply_eq] at h
    exact hl i x y h
  exact (h (blockDiagonal'_apply_ne _ _ _ e)).elim

theorem diagonal848 (i : C) (j : F i) :
    (join848 b hi).L ⟨i,j⟩ ⟨i,j⟩ = (b i).L j j ∧
    (join848 b hi).U ⟨i,j⟩ ⟨i,j⟩ = (b i).U j j :=
  ⟨blockDiagonal'_apply_eq (fun k => (b k).L) i j j,
    blockDiagonal'_apply_eq (fun k => (b k).U) i j j⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.join848
#print axioms Erdos366.Skeleton.Neutral.lower848
#print axioms Erdos366.Skeleton.Neutral.diagonal848
