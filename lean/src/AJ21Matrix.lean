import AI21Basis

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

def two : Mat (m+n) S :=
  Matrix.reindexRingEquiv S (layout m n) (Matrix.fromBlocks X 0 0 Y)

theorem two_entry (i j : Fin m ⊕ Fin n) :
    two X Y (layout m n i) (layout m n j) =
      Matrix.fromBlocks X 0 0 Y i j := by
  unfold two
  rw [Matrix.coe_reindexRingEquiv]
  simp [Matrix.reindex_apply]

theorem two_map (φ : S →+* T) : (two X Y).map φ = two (X.map φ) (Y.map φ) := by
  ext i j
  obtain ⟨a,rfl⟩ := (layout m n).surjective i
  obtain ⟨b,rfl⟩ := (layout m n).surjective j
  rw [Matrix.map_apply,two_entry,two_entry]
  cases a <;> cases b <;> simp

theorem two_mul (X' : Mat m S) (Y' : Mat n S) :
    two X Y * two X' Y' = two (X*X') (Y*Y') := by
  unfold two
  rw [← map_mul,Matrix.fromBlocks_multiply]
  simp

theorem two_one : two (1 : Mat m S) (1 : Mat n S) = 1 := by
  rw [two,Matrix.fromBlocks_one,map_one]

theorem two_unit (hx : IsUnit X) (hy : IsUnit Y) : IsUnit (two X Y) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  exact ⟨⟨two x.val y.val,two (↑x⁻¹) (↑y⁻¹),
    by rw [two_mul,Units.mul_inv,Units.mul_inv,two_one],
    by rw [two_mul,Units.inv_mul,Units.inv_mul,two_one]⟩,rfl⟩

end
end Erdos366.TwoBlocks
