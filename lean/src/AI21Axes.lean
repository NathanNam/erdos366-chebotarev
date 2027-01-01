import AG21Rows
import AG21Basis
import R18Axes

namespace Erdos366.HeadBlock
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
variable {m k : ℕ} {S T : Type} [CommRing S] [CommRing T]

def layout (m k : ℕ) : Layout m k (m+k) := finSumFinEquiv

theorem first_axis (i : Fin m) : left (layout m k) i = Fin.castAdd k i := rfl

theorem last_axis (j : Fin k) : right (layout m k) j = Fin.natAdd m j := rfl

theorem join_append {V : Type} (x : Fin m → V) (y : Fin k → V) :
    BlockFlag.join (layout m k) x y = Fin.append x y := by
  funext j
  rcases cover_axes (layout m k) j with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [join_left,first_axis,Fin.append_left]
  · rw [join_right,last_axis,Fin.append_right]

theorem block_eval (B : Mat k S) (x : Col S (m+k)) :
    Matrix.toLin' (block (layout m k) B) x =
      Fin.append (upper x) (Matrix.toLin' B (lower x)) := by
  funext j
  simp only [Matrix.toLin'_apply]
  rcases cover_axes (layout m k) j with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [Matrix.mulVec,block_left,first_axis,Fin.append_left]
    simp [upper,dotProduct,Pi.single_apply,ite_mul]
  · rw [Matrix.mulVec,block_right,last_axis,Fin.append_right,BlockFlag.pad,join_append]
    change (∑ j, Fin.append (0 : Fin m → S) (B i) j * x j) = _
    rw [Fin.sum_univ_add]
    simp [Fin.append_left,Fin.append_right,Matrix.mulVec,dotProduct,Erdos366.Split.lower]

end
end Erdos366.HeadBlock
