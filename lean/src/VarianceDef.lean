import CrossCover

/-! The pointwise gap between the squared cost at the leaf shares
and the squared count of the input row. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Finset GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
variable {K P S L : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype P] [Fintype S] [Fintype L] {x y : K} {n : ℕ}

def variance (D : Inputs x y P S L n) (i : P) (g : Aut K) (u : ℝ) :=
  (∑ l, (indicator D.marked i l g u : ℝ)^2 / ((2:ℝ)^D.depth l)⁻¹) -
    (counts D.marked i g u : ℝ)^2

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross

#print axioms variance
