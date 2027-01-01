import SK232Prior
import SK232Taps
import SK232Iso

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
variable (p : Plan d G) {C D Y I : Type} [Fintype C] [Fintype D] [Fintype Y] [Fintype I]
  (j : Y → Alphabet d) (e : C ⊕ D ≃ Y)

variable (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)

omit [IsGalois ℚ E] in
theorem addCost232 (M : Matrix I C (𝓞 E)) (h : I → ℝ) (k : D → ℝ) :
    let r := restrictTo d p j
    let s := restrictTo d p (j ∘ fun c => e (.inl c))
    let t := restrictTo d p (j ∘ fun b => e (.inr b))
    sys.C.cost (prior228 r pr l + extension r (pad232 e M) (Sum.elim h k)) =
      sys.C.cost (prior228 s pr l + extension s M h) +
      sys.C.cost (prior228 t pr l + extension t (1 : Matrix D D (𝓞 E)) k) := by
  dsimp only
  rw [priorSplit232 d p j e,paddedTaps232 d p j e]
  rw [← pair232 d p j e sys,map_add,map_add]
  ac_rfl

omit [IsGalois ℚ E] in
/-- No cut ordering is imposed for the splitting identity, and the
omitted columns may carry arbitrary but unchanged increments. -/
theorem splitValue232 (M : Matrix I C (𝓞 E)) (h : I → ℝ) (k : D → ℝ) :
    let r := restrictTo d p j
    let s := restrictTo d p (j ∘ fun c => e (.inl c))
    let t := restrictTo d p (j ∘ fun b => e (.inr b))
    value228 r sys pr l (pad232 e M) 0 (fun i => p.floor i.1 + Sum.elim h k i.2) =
      value228 s sys pr l M 0 (fun i => p.floor i.1 + h i.2) +
      value228 t sys pr l (1 : Matrix D D (𝓞 E)) 0 (fun i => p.floor i.1 + k i.2) := by
  dsimp only [value228]
  rw [sub_zero,sub_zero,sub_zero]
  have he := addCost232 d p j e sys pr l M h k
  exact (congrArg (fun z => z / normalizer (restrictTo d p j)) he).trans (add_div ..)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.addCost232
#print axioms Erdos366.Skeleton.Neutral.splitValue232
