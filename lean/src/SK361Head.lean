import SK357Panel
import SK354Matrix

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
set_option maxHeartbeats 2000000
variable {I J K : Type} [Field K] [Fintype J]

open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
variable (x y c z : E) (g : Aut E) (C r : Option S → ℕ)
    (U : Submodule E (Coord n S → E)) (o : Coord n S → ℕ) (b : ℕ)

omit [IsGalois ℚ E] [Fintype S] in
theorem scalarHead361 (hr : Function.Injective r) (s : S)
    (a : Coord n S → E) (ha : a ∈ U) (hv : a (.inr s) = 1)
    (hz : ∀ i, r (some s) < r (block i) → a i = 0) :
    Grade.Head (priorities n r) U (.inr s) ((monomials S n x y c z g).row (.inr s)) := by
  refine ⟨a,ha,fun i hi => hz i hi,?_⟩
  funext i
  rw [piece_apply]
  by_cases hi : block i = some s
  · have he : i = .inr s := by
      cases i with
      | inl => cases hi
      | inr t => exact congrArg Sum.inr (Option.some.inj hi)
    subst i
    simp [Matrix.row,monomials,hv]
  · have he : priorities n r i ≠ priorities n r (.inr s) := mt (@hr _ _) hi
    rw [ite_eq_right he]
    exact (mono_other g (.inr s) i (Ne.symm hi)).symm

omit [IsGalois ℚ E] in
theorem off361 (a : Coord n S → E) (s : ℕ)
    (ha : ∀ i, s < C (block i) → a i = 0)
    (i : Coord n S) (hi : s < C (block i)) :
    readAt x y c z g i a = 0 := by
  change (∑ t, a t * monomials S n z (-y) (-c) x g t i) = 0
  apply sum_eq_zero
  intro t _
  by_cases he : block t = block i
  · rw [ha t (by rw [he]; exact hi),zero_mul]
  · rw [mono_other g t i he,mul_zero]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scalarHead361
#print axioms Erdos366.Skeleton.Neutral.off361
