import SK1593End
import SK242End
import SK1591End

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


open Global366.GainLink.Packet
open Erdos366.QuotientTerm
omit [IsGalois ℚ E]
variable (T : Type) [Fintype T]
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def padded1595 : Padded d → Padded (blank1593 d T) :=
  Sum.map id (Sum.map (old1593 T) (old1593 T))

def first1595 : Current d → Current (blank1593 d T) :=
  Sum.map (padded1595 d T) (old1593 T)

def letters1595 : Alphabet d → Alphabet (blank1593 d T) :=
  Sum.map (padded1595 d T) (Sum.map (old1593 T) (first1595 d T))

def spare1595 : Alphabet d ⊕ T → Alphabet (blank1593 d T) :=
  Sum.elim (letters1595 d T) (fun a => .inr (.inl (.inr (.inr a))))

theorem inject1595 : Function.Injective (letters1595 d T) := by
  have co := oldInjective1593 (n:=n) (S:=S) T
  have pad : Function.Injective (padded1595 d T) := Function.injective_id.sumMap (co.sumMap co)
  exact pad.sumMap (co.sumMap (pad.sumMap co))

theorem spareInject1595 : Function.Injective (spare1595 d T) := by
  have no : ∀ (a : Alphabet d) (b : T), letters1595 d T a ≠ .inr (.inl (.inr (.inr b))) := by
    rintro (a|((i|s)|r)) b <;> simp [letters1595,old1593]
  rintro (a|b) (a'|b') h
  · exact congrArg Sum.inl (inject1595 d T h)
  · exact (no a b' h).elim
  · exact (no a' b h.symm).elim
  · simpa [spare1595] using h

theorem marks1595 (a : Alphabet d) :
    marks242 (blank1593 d T) (letters1595 d T a) = marks242 d a := by
  rcases a with (j|z)|w <;> rfl

theorem factors1595 (p₀ : ℕ → ℕ) (G : ℕ) (a : Alphabet d) :
    factors (scaledMass (blank1593 d T)) (reserveDepth (blank1593 d T) p₀ G) (letters1595 d T a) =
      factors (scaledMass d) (reserveDepth d p₀ G) a := by
  rcases a with (j|z)|(i|r) <;> rfl

theorem blankMarks1595 (a : T) (p₀ : ℕ → ℕ) (G : ℕ) :
    let x := spare1595 d T (.inr a)
    marks242 (blank1593 d T) x = 0 ∧
      factors (scaledMass (blank1593 d T)) (reserveDepth (blank1593 d T) p₀ G) x = 1 := by
  exact ⟨rfl,rfl⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.padded1595
#print axioms Erdos366.Skeleton.Neutral.first1595
#print axioms Erdos366.Skeleton.Neutral.letters1595
#print axioms Erdos366.Skeleton.Neutral.spare1595
#print axioms Erdos366.Skeleton.Neutral.inject1595
#print axioms Erdos366.Skeleton.Neutral.spareInject1595
#print axioms Erdos366.Skeleton.Neutral.marks1595
#print axioms Erdos366.Skeleton.Neutral.factors1595
#print axioms Erdos366.Skeleton.Neutral.blankMarks1595
