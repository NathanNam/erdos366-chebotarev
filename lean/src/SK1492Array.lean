import SK1492Slot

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


open scoped BigOperators
open Finset WindowPrice Profile Gauss ScaledModel Erdos366.Chain Erdos366.Register Erdos366.Noise
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 5400000
set_option maxRecDepth 32000
variable {K X : Type} [Field K] [NumberField K] {A : Env X}

variable [Fintype X] [Nonempty X] {U I J : Type} [Fintype U] [Fintype I] [Fintype J]
  (q : U → Pack1492 K A) (o : I → Past1492 K A) (W : J → Win K A)
  (B : J → Band) (H V : J → ℝ)
  (he : ∀ j (φ : K →+* ℂ) x, ‖φ (arg1492 (W j) x)‖ ≤ Real.exp (V j))

abbrev Active1492 := Σ u : U, Fin (q u).d × Fin (q u).n
abbrev All1492 (I J : Type) := Active1492 q ⊕ I ⊕ J

def array1492
    (he : ∀ j (φ : K →+* ℂ) x, ‖φ (arg1492 (W j) x)‖ ≤ Real.exp (V j)) :
    All1492 q I J → Slot1492 K A
  | .inl ⟨u,a,i⟩ => ⟨(q u).w a i,(q u).B i,(q u).h a i,none,((q u).full a i).1⟩
  | .inr (.inl i) => ⟨(o i).w,(o i).B,(o i).h,none,(o i).full⟩
  | .inr (.inr j) => ⟨W j,B j,H j,some (V j),he j⟩

local notation "N₀" => Fintype.card (All1492 q I J)
local notation "ι₀" => Fintype.equivFin (All1492 q I J)
local notation "ρ" => array1492 q o W B H V he
def assemble1492 :
    Fin N₀ → Slot1492 K A := ρ ∘ (ι₀).symm

include he in
theorem sum1492 (k : ℝ) :
    (∑ i, (assemble1492 q o W B H V he i).cmd k) =
    (∑ u, (q u).test) + (∑ i, (o i).test) +
      ∑ j, Test.win (W j) (B j) (H j + max (k * V j / (B j).lo) (k * V j / (B j).hi)) := by
  have h := (ι₀).symm.sum_comp fun t => (ρ t).cmd k
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sigma,← add_assoc] at h
  exact h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Active1492
#print axioms Erdos366.Skeleton.Neutral.All1492
#print axioms Erdos366.Skeleton.Neutral.array1492
#print axioms Erdos366.Skeleton.Neutral.assemble1492
#print axioms Erdos366.Skeleton.Neutral.sum1492
