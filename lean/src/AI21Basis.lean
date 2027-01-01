import AI21Axes

namespace Erdos366.HeadBlock
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
variable {m k : ℕ} {S T : Type} [CommRing S] [CommRing T]

def outside (φ : S →+* T) (B : Mat k S) (hB : IsUnit B) :=
  basis (B.map φ) (hB.map φ.mapMatrix)

/-- Both equivalences take flag coordinates back to the original ones.
Compare their inverses on columns, not their forward matrices. -/
theorem flag_diagonal (φ : S →+* T) (B : Mat k S) (hB : IsUnit B) :
    coordinates (layout m k) φ B hB =
      diagonal (LinearEquiv.refl T (Col T m)) (outside φ B hB) := by
  apply LinearEquiv.symm_bijective.injective
  apply LinearEquiv.ext
  intro x
  change Matrix.toLin' ((block (layout m k) B).map φ) x =
    Fin.append (upper x) (Matrix.toLin' (B.map φ) (Erdos366.Split.lower x))
  rw [block_map,block_eval]

end
end Erdos366.HeadBlock
