import SK1595End
import SK245Width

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
omit [IsGalois ℚ E]
set_option maxHeartbeats 620000
variable (T : Type) [Fintype T]

def reduced1633 : Tail (Padded d) (Coord n S) ⊕ T → Alphabet (blank1593 d T) :=
  Sum.elim (fun u => spare1595 d T (.inl (.inr u))) (fun b => spare1595 d T (.inr b))

theorem fullCount1633 :
    (reserves245 (blank1593 d T) (spare1595 d T)).card = Fintype.card (Current d) := by
  let f : Current d ↪ (Alphabet d ⊕ T) :=
    ⟨fun z => .inl (.inr (.inr z)),fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h))⟩
  have hset : reserves245 (blank1593 d T) (spare1595 d T) = Finset.univ.map f := by
    ext z
    simp only [reserves245, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    rcases z with (a|b|z)|b
    · constructor <;> rintro ⟨w,hw⟩ <;> cases hw
    · constructor <;> rintro ⟨w,hw⟩ <;> cases hw
    · exact ⟨fun _ => ⟨z,rfl⟩,fun _ => ⟨first1595 d T z,rfl⟩⟩
    · constructor <;> rintro ⟨w,hw⟩ <;> cases hw
  rw [hset,Finset.card_map,Finset.card_univ]

theorem reducedCount1633 :
    (reserves245 (blank1593 d T) (reduced1633 d T)).card = Fintype.card (Current d) := by
  let f : Current d ↪ ((Tail (Padded d) (Coord n S)) ⊕ T) :=
    ⟨fun z => .inl (.inr z),fun _ _ h => Sum.inr.inj (Sum.inl.inj h)⟩
  have hset : reserves245 (blank1593 d T) (reduced1633 d T) = Finset.univ.map f := by
    ext z
    simp only [reserves245, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    rcases z with (b|z)|b
    · constructor <;> rintro ⟨w,hw⟩ <;> cases hw
    · exact ⟨fun _ => ⟨z,rfl⟩,fun _ => ⟨first1595 d T z,rfl⟩⟩
    · constructor <;> rintro ⟨w,hw⟩ <;> cases hw
  rw [hset,Finset.card_map,Finset.card_univ]

theorem extraCount1633 :
    (reserves245 (blank1593 d T) (spare1595 d T ∘ Sum.inr)).card = 0 := by
  simp [reserves245,spare1595]

theorem extraDepth1633 (p₀ : ℕ → ℕ) (g : ℕ) :
    reserveDepth (blank1593 d T) p₀ g = reserveDepth d p₀ g := by
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reduced1633
#print axioms Erdos366.Skeleton.Neutral.fullCount1633
#print axioms Erdos366.Skeleton.Neutral.reducedCount1633
#print axioms Erdos366.Skeleton.Neutral.extraCount1633
#print axioms Erdos366.Skeleton.Neutral.extraDepth1633
