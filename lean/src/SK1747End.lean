import SK267Sharp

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


open WindowPrice
open scoped BigOperators
set_option maxHeartbeats 1250000
set_option maxRecDepth 17000

omit [IsGalois ℚ E] in
theorem zeroUpper1747 (p : Plan d G) (sys : System E) (pr : Finset Nat.Primes) (l : ℕ)
    (a : Fin p.A) (c : Alphabet d) :
    pieceNet228 d p sys pr l 0 a c ≤ 0 := by
  have hV : ∀ Z : ScaledModel sys.v₀ 0, (pieceTap228 d p 0 0 a c).read Z ≤
      (tapped d p a c).read Z ⊔ leaves267 d p a c Z 0 := by
    intro Z
    simp only [pieceTap228, Test.read_sum, Test.read_tap, Tap.read_zero, Finset.sup_bot]
    exact bot_le
  have h := leafBill267 d p a c sys pr l (t:=0) ⟨le_rfl, by positivity⟩ hV
  rw [pieceNet228,bill228,div_le_iff₀ (mul_pos (batch_pos G) p.out.mass_pos),
      localCap228,cap267,cap267]
  unfold allLength267 at h
  linarith only [h]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.zeroUpper1747
