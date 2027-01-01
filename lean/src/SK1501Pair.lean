import SK1500Normal
import SK1495Paired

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


open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Erdos366.PacketFamily
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000

open Erdos366.SourceCost Erdos366.PacketCosts Erdos366.RunFactors
open Erdos366.RingGate Erdos366.ShadowField Erdos366.RawPacket Erdos366.ImageGate
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts


open Erdos366.UniformStep Erdos366.MarkerFee Erdos366.BillIdentity
open scoped BigOperators NumberField

variable {J : Type} [Fintype J] {X Y Z : Type} {A : Env X} {I : Sector}
  {D : Type} [AddCommGroup D] [Module (𝓞 E) D]
  [AddCommGroup Y] [Module (𝓞 E) Y] [AddCommGroup Z] [Module (𝓞 E) Z]

def target1501 (Y Z : Type) : J ⊕ J → Type := Sum.elim (fun _ => Y) (fun _ => Z)

abbrev additive1501 (Y Z : Type) [AddCommGroup Y] [AddCommGroup Z] :
    ∀ s : J ⊕ J, AddCommGroup (target1501 Y Z s)
  | .inl _ => inferInstanceAs (AddCommGroup Y)
  | .inr _ => inferInstanceAs (AddCommGroup Z)

attribute [local instance] additive1501

abbrev scalar1501 (E Y Z : Type) [Field E] [NumberField E]
    [AddCommGroup Y] [Module (𝓞 E) Y] [AddCommGroup Z] [Module (𝓞 E) Z] :
    ∀ s : J ⊕ J, Module (𝓞 E) (target1501 Y Z s)
  | .inl _ => inferInstanceAs (Module (𝓞 E) Y)
  | .inr _ => inferInstanceAs (Module (𝓞 E) Z)

attribute [local instance] scalar1501

def observe1501 (r : J → D →ₗ[𝓞 E] Y) (s : J → D →ₗ[𝓞 E] Z) :
    ∀ k : J ⊕ J, D →ₗ[𝓞 E] target1501 Y Z k
  | .inl j => r j
  | .inr j => s j

variable (r : J → D →ₗ[𝓞 E] Y) (s : J → D →ₗ[𝓞 E] Z)
  (z : X → D)
  (q : ∀ j, Table E A I (fun w => r j (z w)))
  (u : ∀ j, Table E A I (fun w => s j (z w)))

def tables1501 :
    ∀ k : J ⊕ J, Table E A I ((observe1501 r s k).toAddMonoidHom ∘ z)
  | .inl j => q j
  | .inr j => u j

omit [IsGalois ℚ E] [NumberField E] [Fintype J] [Module (𝓞 E) Y] [Module (𝓞 E) Z] in
theorem supported1501 (S₀ : Set ℕ) (hy : Output E S₀ Y) (hz : Output E S₀ Z)
    (k : J ⊕ J) : Output E S₀ (target1501 Y Z k) := by
  cases k with
  | inl _ => exact hy
  | inr _ => exact hz

omit [IsGalois ℚ E] in
theorem schedule1501 (a b : J → ℝ) :
    tapList (tables1501 r s z q u) (Sum.elim a b) (Finset.univ : Finset (J ⊕ J)).toList =
      (∑ j, (q j).test (a j)) + (∑ j, (u j).test (b j)) := by
  rw [tapList, Finset.sum_map_toList, Fintype.sum_sum_type]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.target1501
#print axioms Erdos366.Skeleton.Neutral.additive1501
#print axioms Erdos366.Skeleton.Neutral.scalar1501
#print axioms Erdos366.Skeleton.Neutral.observe1501
#print axioms Erdos366.Skeleton.Neutral.tables1501
#print axioms Erdos366.Skeleton.Neutral.supported1501
#print axioms Erdos366.Skeleton.Neutral.schedule1501
