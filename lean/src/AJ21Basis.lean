import AJ21Matrix

namespace Erdos366.TwoBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.HeadBlock
variable {m n : ℕ} {S T : Type} [CommRing S] [CommRing T]
  (X : Mat m S) (Y : Mat n S)

theorem two_eval (x : Col S (m+n)) :
    Matrix.toLin' (two X Y) x =
      Fin.append (Matrix.toLin' X (upper x)) (Matrix.toLin' Y (Erdos366.Split.lower x)) := by
  have h₁ (i : Fin m) : two X Y (left (layout m n) i) = Fin.append (X i) 0 := by
    rw [← join_append]
    funext j
    rcases cover_axes (layout m n) j with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [join_left]
      exact two_entry X Y (.inl i) (.inl j)
    · rw [join_right]
      exact two_entry X Y (.inl i) (.inr j)
  have h₂ (i : Fin n) : two X Y (right (layout m n) i) = Fin.append 0 (Y i) := by
    rw [← join_append]
    funext j
    rcases cover_axes (layout m n) j with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [join_left]
      exact two_entry X Y (.inr i) (.inl j)
    · rw [join_right]
      exact two_entry X Y (.inr i) (.inr j)
  funext j
  simp only [Matrix.toLin'_apply]
  rcases cover_axes (layout m n) j with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [Matrix.mulVec,h₁,first_axis,Fin.append_left]
    change (∑ j, Fin.append (X i) (0 : Fin n → S) j * x j) = _
    rw [Fin.sum_univ_add]
    simp [Fin.append_left,Fin.append_right,Matrix.mulVec,dotProduct,upper]
  · rw [Matrix.mulVec,h₂,last_axis,Fin.append_right]
    change (∑ j, Fin.append (0 : Fin m → S) (Y i) j * x j) = _
    rw [Fin.sum_univ_add]
    simp [Fin.append_left,Fin.append_right,Matrix.mulVec,dotProduct,Erdos366.Split.lower]

theorem basis_two (hx : IsUnit X) (hy : IsUnit Y) (φ : S →+* T) :
    outside φ (two X Y) (two_unit X Y hx hy) =
      diagonal (outside φ X hx) (outside φ Y hy) := by
  apply LinearEquiv.symm_bijective.injective
  apply LinearEquiv.ext
  intro x
  change Matrix.toLin' ((two X Y).map φ) x =
    Fin.append (Matrix.toLin' (X.map φ) (upper x))
      (Matrix.toLin' (Y.map φ) (Erdos366.Split.lower x))
  rw [two_map,two_eval]

end
end Erdos366.TwoBlocks
