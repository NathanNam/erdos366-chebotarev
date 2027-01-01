import CY11History
import SK141Joint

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


open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.TwoCuts
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

def jointBody1494 {X Y : Type} [Finite X] [Finite Y]
    (b : Family X) (b' : Family Y) : Family (X × Y) :=
  fun P => (b P).comap Prod.fst + (b' P).comap Prod.snd

variable {X Y : Type} [Finite X] [Finite Y] {b : Family X} {b' : Family Y}

theorem floorProd1494 (hb : HasFloor b) (hc : HasFloor b') :
    HasFloor (jointBody1494 b b') := by
  intro P
  have hx := (hb P).comap (Prod.fst : X × Y → X)
  have hy := (hc P).comap (Prod.snd : X × Y → Y)
  simp only [Body.comap_tap, Function.id_comp] at hx hy
  change Holds _ (tap P 0 (fun w : X × Y => (w.1,w.2)))
  rw [tap_pair]
  exact (hx.right _).add (hy.left _)

omit [IsGalois ℚ E] in
theorem actualProd1494 {v : FinPlace E} {κ : ℝ} [Nonempty X] [Nonempty Y]
    (L : ScaledModel v κ) (A : Env X) (B : Env Y) (hb : HasFloor b) (hc : HasFloor b') :
    actual L (A.prod B) (jointBody1494 b b') = (actual L A b).prod (actual L B b') := by
  apply Ctx.ext
  · rfl
  funext i
  rw [actual_body L _ (floorProd1494 hb hc), Ctx.prod_b,
    actual_body L _ hb, actual_body L _ hc]
  rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.jointBody1494
#print axioms Erdos366.Skeleton.Neutral.floorProd1494
#print axioms Erdos366.Skeleton.Neutral.actualProd1494
