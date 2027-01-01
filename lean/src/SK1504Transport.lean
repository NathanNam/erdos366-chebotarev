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

variable {β K N X Y U V : Type} [Fintype β] [Fintype K] [Fintype N]
  [Fintype X] [Nonempty X] [Fintype U] [Nonempty U]
  [Fintype Y] [Nonempty Y] [Fintype V] [Nonempty V]
  {tag : β → Sector} {A : Env X} {A' : Env U} {B : Env Y} {B' : Env V}
  {I : Sector} {t : Tree β Unit} {δ : 𝓞 E}
  {j : Y → X} {j' : V → U} {b : Family Y} {b' : Family V}
  {z : Y → K → Extension (batch G) δ} {z' : V → N → Extension (batch G) δ}
  {ds : K → Erdos366.TwoCuts.Leaves E G tag A} {ds' : N → Erdos366.TwoCuts.Leaves E G tag A'}

omit [IsGalois ℚ E] in
theorem extendedFormed1504 {r : Y ≃ V} (hr : B.IsIso B' r) (u : Formed ds δ I t B j b z) :
    Formed ds δ I t B' (j ∘ r.symm) (fun P => (b P).comap r.symm) (z ∘ r.symm) := by
  obtain ⟨a,g,h,rfl⟩ := u
  have hp : HasFloor (fun P => (b P).comap r.symm) := by
    intro P
    have hy := (h.2.1 P).comap r.symm
    rw [Body.comap_tap,Function.id_comp] at hy
    exact hy.mono (Body.tap_mono _ _ fun _ _ h' => r.symm.injective h')
  refine ⟨a,fun i => g i ∘ r.symm,?_,rfl⟩
  refine ⟨fun _ _ _ hx => h.1 (hr.symm.local hx),hp,h.2.2.1.pull hr.symm.local,?_,?_⟩
  · intro i hi
    obtain ⟨hz,hb⟩ := h.2.2.2.1 i hi
    exact ⟨hz.comp hr.symm.local,fun w => hb (r.symm w)⟩
  intro v κ Z
  have hiso : (actual Z B b).Iso (actual Z B' (fun P => (b P).comap r.symm))
      (fun _ => r.symm) := by
    refine ⟨Eventually.of_forall fun _ => hr.symm,Eventually.of_forall fun i => ?_⟩
    rw [actual_body Z B' hp,actual_body Z B h.2.1]
  obtain ⟨rep,sh⟩ := h.2.2.2.2 Z
  have hext := replay_more rep (replayIso1494 hiso)
  rw [add_zero] at hext
  exact ⟨hext,fun i hi a ha => keep_shadow (sh i hi a ha) hiso.ext⟩

omit [IsGalois ℚ E] in
theorem transportFormed1504 {e : X ≃ U} {r : Y ≃ V} (he : A.IsIso A' e) (hr : B.IsIso B' r)
    (u : Formed ds δ I t B j b z) :
    Formed (relabel1494 he ds) δ I t B' (e ∘ j ∘ r.symm) (fun P => (b P).comap r.symm)
      (z ∘ r.symm) :=
  relabelFormed1494 he (extendedFormed1504 hr u)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extendedFormed1504
#print axioms Erdos366.Skeleton.Neutral.transportFormed1504
