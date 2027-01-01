import SK1163End
import OAI.NumberTheory.Beal.Gauss.Valid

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


open Finset Gauss Cone.Proof OAI.NumberTheory.ExtendedRiemannHypothesis
attribute [local instance] Cone.costs
set_option maxHeartbeats 4500000
set_option maxRecDepth 38000
variable {X K ν : Type} [Field K] (T : Trial K ν X)

/-- Translate the whole trial, including every power leg. -/
def normalized1164 (t : ℝ) : Trial K ν X :=
  { T with
    tap := T.tap.map (· + -up t) ⊔ View.copy 0 id
    site := fun s => T.site s + -up t
    sep := fun _ _ h => (h 0).2 rfl }

theorem zero1164 (t : ℝ) : (normalized1164 T t).tap.Has 0 id :=
  fun _ _ h => h.2 rfl

theorem arch1164 [Fintype X] {F : Type} [Field F] (i : F →+* K)
    (radius : (F →+* ℂ) → ν → ℝ) (M : (F →+* ℂ) → ℝ)
    {J : Type} [Fintype J] (sign : J → ν → Bool) (t : ℝ) :
    (normalized1164 T t).Arch i radius M sign ↔ T.Arch i radius M sign := Iff.rfl

theorem body1164 [Finite ν] [Finite X] {B : Type} [Field B] (a : Arena K B)
    (p : PriceAt B) (w : ν → ℝ) (t : ℝ) :
    (normalized1164 T t).body a p w =
      (T.body a p w + Body.tap p.lab (up t) id).shift (-up t) := by
  rw [Body.add_shift,Body.shift_tap,add_neg_cancel,Trial.body,Trial.body,
    Body.add_shift,Body.shift_view,Body.sum_shift]
  simp only [Leg.shift_atSite]
  rw [add_right_comm]
  unfold normalized1164
  rw [Body.view_sup]
  rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.normalized1164
#print axioms Erdos366.Skeleton.Neutral.zero1164
#print axioms Erdos366.Skeleton.Neutral.arch1164
#print axioms Erdos366.Skeleton.Neutral.body1164
