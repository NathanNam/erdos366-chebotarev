import SK1672Codes
import SK1671End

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


open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.Action Erdos366
open scoped NumberField BigOperators
set_option maxHeartbeats 830000
set_option maxRecDepth 12000
variable (v : FinPlace E) (j : ℕ) (Q : Finset ℕ)

omit [IsGalois ℚ E] in
theorem project1672 (sp : Split E v.resPrime.val)
    (hQ : ∀ q ∈ Q, q ≠ 0 ∧ q ≠ v.resPrime.val) :
    ∃ z : codes1672 v j Q → 𝓞 E,
      (∀ y (σ : E →+* ℂ), ‖σ (z y)‖ ≤
        ModO.repConstant (RingOfIntegers.basis E) *
          ((v.resPrime.val:ℝ)^j * ∏ q ∈ Q, (q:ℝ))) ∧
      (∀ r : ℕ, ∀ y g, ∀ h : j ≤ (Tile.place (branch1561 v g)).e * r,
        Tile.project (branch1561 v g) h (modO (v.resPrime.val^r) (z y)) = y (.inl g)) ∧
      ∀ y, ∀ x : residueSlots1672 E Q, residueMap x.2.val (z y) = y (.inr x) := by
  obtain ⟨z,hz,hj,hr⟩ := representatives1671 v sp j Q hQ
  let pack : codes1672 v j Q → joint1671 v j Q := fun y => ⟨fun g => y (.inl g),fun q w => y (.inr ⟨q,w⟩)⟩
  exact ⟨fun y => z (pack y), fun y => hz (pack y), fun r y g => hj r (pack y) g,
    fun y x => hr (pack y) x.1 x.2⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.project1672
