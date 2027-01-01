import SK351End
import SK352End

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component
open Finset
set_option maxHeartbeats 1500000
variable (x y c z : E) (g : Aut E) (U : S → S → Prop)
  (w : S → S → ℕ) (L : P → Coord n S → E) (τ : E →ₐ[ℚ] ℂ)

def mix354 (U : S → S → Prop) (w : S → S → ℕ) (v : Coord n S → E) : Coord n S → E :=
  Sum.elim (fun i => v (.inl i)) (fun b => ∑ i, (w b i:E) * (if U b i then v (.inr i) else 0))

omit [IsGalois ℚ E] in
theorem scalar354 (v : Coord n S → E) (b : S) :
    readAt x y c z g (.inr b) v = v (.inr b) := by
  simp [readAt,Fintype.sum_sum_type,monomials,Matrix.one_apply]

omit [IsGalois ℚ E] in
theorem sym354 (v : Coord n S → E) (i : Fin (n+1)) :
    readAt x y c z g (.inl i) (mix354 U w v) = readAt x y c z g (.inl i) v := by
  simp [readAt,Fintype.sum_sum_type,monomials,mix354]

def first354 (U : S → S → Prop) (r : S → S) (v : Coord n S → E) : Coord n S → E :=
  Sum.elim (fun i => v (.inl i)) (fun b => if U b (r b) then v (.inr (r b)) else 0)

omit [IsGalois ℚ E] in
theorem firstRead354 (r : S → S) (v : Coord n S → E) (i : Fin (n+1)) :
    readAt x y c z g (.inl i) (first354 U r v) = readAt x y c z g (.inl i) v := by
  simp [readAt,Fintype.sum_sum_type,monomials,first354]

omit [IsGalois ℚ E] in
theorem lift354 (r : S → S) (hr : ∀ i, U i (r i)) (v : Coord n S → E) (i : Coord n S) :
    readAt x y c z g i (first354 U r v) =
      readAt x y c z g (Sum.map id r i) v := by
  cases i with
  | inl i => exact firstRead354 x y c z g U r v i
  | inr i => simp only [Sum.map_inr,scalar354,first354,Sum.elim_inr,hr,ite_true]

structure Test354 (E : Type) [Field E] [NumberField E] (n : ℕ) (P S : Type) where
  g : Aut E
  τ : E →ₐ[ℚ] ℂ
  q : P → ℕ
  o : Coord n S → ℕ
  b : ℕ
  e : Pairing q o b

abbrev Id354 (t : Test354 E n P S) := {i // t.b ≤ t.o i}

def col354 (t : Test354 E n P S) (i : Id354 t) : Option S := block i.val

omit [IsGalois ℚ E] [Fintype P] [Fintype S] in
theorem inj354 (t : Test354 E n P S) (i j : Id354 t) (b : S)
    (hi : col354 t i = some b) (hj : col354 t j = some b) : i = j := by
  apply Subtype.ext
  have aux (l : Id354 t) (h : col354 t l = some b) : l.val = Sum.inr b := by
    rcases l with ⟨(a|a),h'⟩
    · cases h
    · exact congrArg Sum.inr (Option.some.inj h)
  exact (aux i hi).trans (aux j hj).symm


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mix354
#print axioms Erdos366.Skeleton.Neutral.scalar354
#print axioms Erdos366.Skeleton.Neutral.sym354
#print axioms Erdos366.Skeleton.Neutral.first354
#print axioms Erdos366.Skeleton.Neutral.firstRead354
#print axioms Erdos366.Skeleton.Neutral.lift354
#print axioms Erdos366.Skeleton.Neutral.Test354
#print axioms Erdos366.Skeleton.Neutral.Id354
#print axioms Erdos366.Skeleton.Neutral.col354
#print axioms Erdos366.Skeleton.Neutral.inj354
