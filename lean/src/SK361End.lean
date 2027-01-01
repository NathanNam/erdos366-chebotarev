import SK361Head
import SK361Dual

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
set_option maxHeartbeats 1080000
variable {I J K : Type} [Field K] [Fintype J]

open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
variable (x y c z : E) (g : Aut E) (C r : Option S → ℕ)
    (U : Submodule E (Coord n S → E)) (o : Coord n S → ℕ) (b : ℕ)

omit [IsGalois ℚ E] in
theorem minor361 (Y : {i // b ≤ o i} → Coord n S → E)
    (hd : genericDet Y (Equiv.refl _) (fun j => readAt x y c z g j.val) ≠ 0)
    (ha : ∀ i, Y i ∈ U)
    (hs : ∀ i j, C (block i.val) < C (block j) → Y i j = 0)
    (i : {i // b ≤ o i}) :
    ∃ a ∈ U, (∀ t, C (block i.val) < C (block t) → a t = 0) ∧
      ∀ j : {i // b ≤ o i}, readAt x y c z g j.val a =
        @ite E (i=j) (Classical.propDecidable _) 1 0 := by
  exact dual361 U (fun a => C (block a))
    (fun i => C (block i.val)) Y (fun j => readAt x y c z g j.val)
    ha hs (fun i j hj => off361 x y c z g C (Y i) _ (hs i) j.val hj) hd i

omit [IsGalois ℚ E] in
theorem heads361 (hr : Function.Injective r)
    (A : {i // b ≤ o i} → Coord n S → E)
    (ha : ∀ i, A i ∈ U)
    (hs : ∀ i j, C (block i.val) < C (block j) → A i j = 0)
    (hd : genericDet A (Equiv.refl _) (fun j => readAt x y c z g j.val) ≠ 0)
    (hf : ∀ s, b ≤ o (.inr s) → ∀ t, r (some s) < r (block t) →
       C (some s) < C (block t) ∨ ∃ a, t = .inr a ∧ b ≤ o t) :
    ∀ s, b ≤ o (.inr s) → Grade.Head (priorities n r) U (.inr s)
      ((monomials S n x y c z g).row (.inr s)) := by
  intro s h
  let i : {i // b ≤ o i} := ⟨.inr s,h⟩
  obtain ⟨v,hv,hh,hv'⟩ := minor361 x y c z g C U o b A hd ha hs i
  refine scalarHead361 x y c z g r U hr s v hv ?_ ?_
  · have hv₁ := hv' i
    rw [ite_eq_left (rfl : i = i)] at hv₁
    exact (scalar354 x y c z g v s).symm.trans hv₁
  · intro t ht
    rcases hf s h t ht with he|⟨a,rfl,ha'⟩
    · exact hh t he
    let j : {i // b ≤ o i} := ⟨.inr a,ha'⟩
    have hij : i ≠ j := by
      intro hij
      exact ht.ne (congrArg (fun q : {i // b ≤ o i} => r (block q.val)) hij)
    have hj := hv' j
    rw [ite_eq_right hij] at hj
    exact (scalar354 x y c z g v a).symm.trans hj


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.minor361
#print axioms Erdos366.Skeleton.Neutral.heads361
