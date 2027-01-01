import Y19Pad
import R18Signed

namespace Erdos366.Bands
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Diagonal Erdos366.Sep
variable {ι : Type} [Fintype ι] {m : ℕ} {R : Type} 
    {p : Nat.Primes} {E : Type} [Field E] 

def oldInput (x : Fin (larger m ι) → R) (j : Fin m) :=
  x (Fintype.equivFin (Fin m ⊕ ι) (.inl j))

def extraInput (x : Fin (larger m ι) → R) (j : ι) :=
  x (Fintype.equivFin (Fin m ⊕ ι) (.inr j))

theorem split_left (x : Fin m → R) (y : ι → R) :
    oldInput (joinVec x y) = x := by
  funext j
  simp [oldInput,joinVec]

theorem split_right (x : Fin m → R) (y : ι → R) :
    extraInput (joinVec x y) = y := by
  funext j
  simp [extraInput,joinVec]

theorem split_vec (w : Fin (larger m ι) → R) :
    joinVec (oldInput w) (extraInput w) = w := by
  funext j
  obtain ⟨i,rfl⟩ := (Fintype.equivFin (Fin m ⊕ ι)).surjective j
  cases i <;> simp [oldInput,extraInput,joinVec]

/-- The supplied coordinate equivalence acts on the old columns only. -/
def padFlag (ι : Type) [Fintype ι] (F : Coordinates p E m) : Coordinates p E (larger m ι) where
  toFun w := joinVec (F (oldInput w)) (extraInput w)
  invFun w := joinVec (F.symm (oldInput w)) (extraInput w)
  left_inv w := by dsimp only; rw [split_left, split_right, F.symm_apply_apply, split_vec]
  right_inv w := by dsimp only; rw [split_left, split_right, F.apply_symm_apply, split_vec]
  map_add' w z := by
    change joinVec (F (oldInput w + oldInput z)) (extraInput w + extraInput z) = _
    rw [map_add]
    funext j
    obtain ⟨i,rfl⟩ := (Fintype.equivFin (Fin m ⊕ ι)).surjective j
    cases i <;> simp [joinVec]
  map_smul' c w := by
    change joinVec (F (c • oldInput w)) (c • extraInput w) = _
    rw [map_smul]
    funext j
    obtain ⟨i,rfl⟩ := (Fintype.equivFin (Fin m ⊕ ι)).surjective j
    cases i <;> simp [joinVec]

theorem padFlag_apply (F : Coordinates p E m)
    (w : Fin m → (prism p).R E) (z : ι → (prism p).R E) :
    padFlag ι F (joinVec w z) = joinVec (F w) z := by
  change joinVec (F (oldInput _)) (extraInput _) = _
  rw [split_left,split_right]

end
end Erdos366.Bands
