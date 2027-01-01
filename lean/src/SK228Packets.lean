import SK228Split
import SK228Debit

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
variable (p : Plan d G) {C D : Type} [Fintype C] [Fintype D] (j : C → Alphabet d)
  (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)

/-- The individual net price after subtracting the two marker charges,
the prefix charge and the packet's own background. -/
def pieceNet228 (t : ℝ) (a : Fin p.A) (c : Alphabet d) : ℝ :=
  bill228 d p sys pr l a c (sys.C.cost (piece228 d p pr l t a c))

omit [IsGalois ℚ E] in
theorem priceAt228 (M : Matrix D C (𝓞 E)) (hM : Function.Injective M.mulVec) (t : ℝ) :
    value228 (restrictTo d p j) sys pr l M (debit228 d p j sys pr l) (fun _ => t) =
      (∑ a : Fin p.A, ∑ c : C, pieceNet228 d p sys pr l t a (j c)) / p.A := by
  rw [uniform228 _ _ _ _ M hM t,split228,debit228,background228]
  exact billTotal228 d p j sys pr l (fun a c => sys.C.cost (piece228 d p pr l t a (j c)))

omit [IsGalois ℚ E] in
theorem priorAt228 :
    priorError d p sys pr l j =
      (∑ a : Fin p.A, ∑ c : C, bill228 d p sys pr l a (j c)
        (sys.C.cost (piecePrior228 d p pr l a (j c)))) / p.A := by
  rw [priorError,priorCost,sub_div,← sub_add_eq_sub_sub,background228]
  change sys.C.cost (prior228 (restrictTo d p j) pr l) / _ - _ = _
  rw [splitPrior228]
  exact billTotal228 d p j sys pr l (fun a c => sys.C.cost (piecePrior228 d p pr l a (j c)))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pieceNet228
#print axioms Erdos366.Skeleton.Neutral.priceAt228
#print axioms Erdos366.Skeleton.Neutral.priorAt228
