import SK362Basis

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
set_option maxHeartbeats 2000000
variable {I J K : Type} [Field K] [Fintype J]
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
variable {V : Type} [AddCommGroup V] [Module K V] [Fintype I]

variable (U : S → S → Prop) (w : S → S → ℕ)
  {q : P → Profile (Aut E)} {f : S → Profile (Aut E)} (F : Global366.SlotEnergy.Component.Plan x y n q f)
  (g : Aut E) (u : ℝ) (hu : 0 < u) (b : ℕ) (hb : 0 < b)

def reRows362 (o : Coord n S → ℕ)
    (e : {i // b ≤ o i} ≃ {i // b ≤ finalOrders f n g u i}) :=
  fun i => mix354 U w (F.rows.finalRows g u (e i).val)

include hu hb in
omit [IsGalois ℚ E] in
theorem membership362 (o : Coord n S → ℕ)
    (e : {i // b ≤ o i} ≃ {i // b ≤ finalOrders f n g u i}) (i : {i // b ≤ o i}) :
    reRows362 U w F g u b o e i ∈
      level E (mix354 U w ∘ F.old) (fun a => q a g u) b :=
  member362 (F.rows.basis g u hu b hb) (mixMap362 U w) (e i)

include hu hb in
omit [IsGalois ℚ E] in
theorem pivot362 (o : Coord n S → ℕ)
    (e : {i // b ≤ o i} ≃ {i // b ≤ finalOrders f n g u i})
    (h : ∀ d : Pairing (fun i => q i g u) o b,
      rawDet (mix354 U w ∘ F.old) x y F.c F.d g _ _ _ d ≠ 0) :
    genericDet (reRows362 U w F g u b o e) (Equiv.refl _)
      (fun i => readAt x y F.c F.d g i.val) ≠ 0 := by
  let D := F.rows.basis g u hu b hb
  exact basis362 D e (mixMap362 U w) (fun i => readAt x y F.c F.d g i.val) (h _)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reRows362
#print axioms Erdos366.Skeleton.Neutral.membership362
#print axioms Erdos366.Skeleton.Neutral.pivot362
