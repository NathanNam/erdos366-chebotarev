import SK1494Replay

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


open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.RemovalGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

theorem replayIso1494 {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {e : ∀ i, Q i ≃ P i} (iso : Γ.Iso Δ e) :
    Replay Γ Δ (fun i => e i) 0 := by
  refine ⟨iso.ext,fun _ => 0,iso.body.mono fun _ hi => by rw [add_zero]; exact hi,?_⟩
  intro D _ _ Ξ k l
  refine ⟨D,_,_,Ξ,fun i => (e i).symm ∘ k i,fun _ => id,.start,?_⟩
  filter_upwards [l.local', iso.symm.ext.local'] with i h h'
  refine ⟨⟨?_,?_,?_⟩,by simp⟩
  · funext w
    exact (e i).apply_symm_apply (k i w)
  · intro x y hy
    exact ⟨y,⟨(e i).symm_apply_eq.mpr hy.symm,rfl⟩,fun _ p => p.2⟩
  · intro J v w
    exact ⟨fun s => ⟨h' (h s),s⟩,And.right⟩

theorem baseIso1494 {K X Y : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (L : ScaledModel v κ) {A : Env X} {B : Env Y} {e : Y ≃ X} (h : B.IsIso A e) :
    Replay (Ctx.base L.series (fun _ => A)) (Ctx.base L.series (fun _ => B)) (fun _ => ⇑e) 0 := by
  refine replayIso1494 (e := fun _ => e) ⟨Eventually.of_forall fun _ => h, Eventually.of_forall fun i => ?_⟩
  rw [Ctx.base_b, Ctx.base_b, Body.comap_tap]
  apply le_antisymm <;> apply Body.tap_mono
  · exact fun _ _ h' => e.injective h'
  · exact fun _ _ h' => congrArg e h'


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.replayIso1494
#print axioms Erdos366.Skeleton.Neutral.baseIso1494
