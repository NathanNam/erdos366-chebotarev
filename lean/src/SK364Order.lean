import SK359End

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
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice
open Finset
variable {I : Type} [Fintype I]
set_option maxHeartbeats 1300000

def pair364 (C t : I → ℕ) (i : I) := C i * (univ.sup t + 1) + t i

theorem pairLE364 (C t : I → ℕ) {i j : I} (h : pair364 C t i ≤ pair364 C t j) :
    C i < C j ∨ (C i = C j ∧ t i ≤ t j) := by
  have hj := le_sup (f:=t) (mem_univ j)
  unfold pair364 at h
  rcases lt_trichotomy (C i) (C j) with hh|hh|hh
  · exact Or.inl hh
  · rw [hh] at h
    exact Or.inr ⟨hh,Nat.le_of_add_le_add_left h⟩
  · have hm := Nat.mul_le_mul_right (univ.sup t + 1) (show C j + 1 ≤ C i from hh)
    rw [Nat.add_mul,one_mul] at hm
    omega

theorem order364 (C : Option S → ℕ) (t : S → ℕ) (hf : S → S → Prop)
    (hs : ∀ s, C none ≠ C (some s))
    (hm : ∀ i j, C (some i) = C (some j) → t i ≤ t j → hf i j) :
    ∃ r : Option S → ℕ, Function.Injective r ∧
      (∀ i, r none < r i → C none < C i) ∧
      ∀ s (a : Coord n S), r (some s) < r (block a) →
        C (some s) < C (block a) ∨ ∃ j, a = .inr j ∧ hf s j := by
  let z : Option S → ℕ := fun i => i.elim 0 t
  let f := pair364 C z
  refine ⟨Guide.code f,Guide.code_inj f,?_,?_⟩
  · intro a ha
    rcases pairLE364 C z (Guide.code_le ha.le) with h|h
    · exact h
    cases a with
    | none => exact (lt_irrefl _ ha).elim
    | some s => exact (hs s h.1).elim
  · intro s a ha
    rcases pairLE364 C z (Guide.code_le ha.le) with h|h
    · exact Or.inl h
    cases a with
    | inl j => exact (hs s h.1.symm).elim
    | inr j => exact Or.inr ⟨j,rfl,hm s j h.1 h.2⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pair364
#print axioms Erdos366.Skeleton.Neutral.pairLE364
#print axioms Erdos366.Skeleton.Neutral.order364
