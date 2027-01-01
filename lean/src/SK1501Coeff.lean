import SK1495Paired
import SK1500Normal
import DD12Table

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


open Erdos366.RingGate Erdos366.SingleRuns Erdos366.MarkerFee
open Erdos366.CascadeGate Erdos366.QuotientTerm
open Erdos366.ShadowField Erdos366.PacketFamily Erdos366.SourceCost
set_option maxRecDepth 22000

def coeff1501 (δ : 𝓞 E) (i : Fin (batch G)) :
    Extension (batch G) δ →ₗ[𝓞 E] 𝓞 E :=
  (LinearMap.proj i).comp (coefficientEquiv (batch_positive G) δ).symm.toLinearMap

omit [IsGalois ℚ E] [NumberField E] in
theorem coeffVector1501 (δ : 𝓞 E) (i : Fin (batch G)) (v : Fin (batch G) → 𝓞 E) :
    coeff1501 δ i (vector (batch G) δ v) = v i :=
  congrFun ((coefficientEquiv (batch_positive G) δ).symm_apply_apply v) i

omit [IsGalois ℚ E] in
theorem coeffTable1501 (δ : 𝓞 E) (i : Fin (batch G)) (z : Vec (Erdos366.PacketFamily.Coord E G)) :
    coeff1501 δ i (Erdos366.ShadowProduct.table (batch_positive G) δ (frame E) z) =
      frame E (fun j => z (i,j)) :=
  coeffVector1501 δ i (fun b => frame E (fun j => z (b,j)))

variable {K Y : Type}

omit [IsGalois ℚ E] in
theorem coeffOutput1501 (δ : 𝓞 E) (i : Fin (batch G))
    (z : K → Y → Vec (Erdos366.PacketFamily.Coord E G)) (w : Y) (a : K) :
    coeff1501 δ i (outputs (Erdos366.ShadowProduct.table (batch_positive G) δ (frame E)) z w a) =
      frame E (fun j => z a w (i,j)) :=
  coeffTable1501 δ i (z a w)

omit [IsGalois ℚ E] in
theorem coeffFormed1501 {β X : Type} [Fintype β] [Fintype K] [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] {tag : β → Sector} {I : Sector} {t : Tree β Unit}
    {A : Env X} {B : Env Y} {j : Y → X} {b : Erdos366.TwoCuts.Family Y}
    {ds : K → Erdos366.TwoCuts.Leaves E G tag A} {δ : 𝓞 E}
    {out : Y → K → Extension (batch G) δ} (h : Formed ds δ I t B j b out) :
    (∀ a i, B.Typed (rootSector t) (fun w => coeff1501 δ i (out w a))) ∧
    ∃ z : K → Y → Vec (Erdos366.PacketFamily.Coord E G),
      out = outputs (Erdos366.ShadowProduct.table (batch_positive G) δ (frame E)) z ∧
      ∀ a w i, coeff1501 δ i (out w a) = frame E (fun r => z a w (i,r)) := by
  obtain ⟨_,z,hz,rfl⟩ := h
  exact ⟨fun a i => (joint_type hz).post (fun w => coeff1501 δ i (w a)),
    z,rfl,fun a w i => coeffOutput1501 δ i z w a⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.coeff1501
#print axioms Erdos366.Skeleton.Neutral.coeffVector1501
#print axioms Erdos366.Skeleton.Neutral.coeffTable1501
#print axioms Erdos366.Skeleton.Neutral.coeffOutput1501
#print axioms Erdos366.Skeleton.Neutral.coeffFormed1501
