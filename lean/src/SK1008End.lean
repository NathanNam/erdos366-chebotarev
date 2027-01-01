import SK1007End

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {X Y U : Type} [Finite X] [Finite Y] [Fintype U] {L : PriceModel}
set_option maxHeartbeats 6700000

def joined1008 (h : U → ℝ) (b : Body L X) (q : Body L (X × (U → Y))) :=
  b.comap Prod.fst +
    (∑ k, Body.tap L (up (h k)) (fun z : X × (U → Y) => z.2 k)) + q

theorem sep1008 (h : U → ℝ) {b : Body L X} (hb : b.Sep)
    (q : Body L (X × (U → Y))) : (joined1008 h b q).Sep := by
  have hn := Body.sep_pi (Y:=fun _ : U => Y)
    (b:=fun k => Body.tap L (up (h k)) id)
    (fun k => Body.sep_tap _)
  have hp := (hb.prod hn).add_right q
  simp only [Body.comap_sum, Body.comap_tap, Function.comp_def, id_eq] at hp
  exact hp

theorem translate1008 (h : U → ℝ) (b : Body L X) (q : Body L (X × (U → Y))) (t : ℝ) :
    (joined1008 h b q).shift (up t) =
      joined1008 (fun k => h k + t) (b.shift (up t)) (q.shift (up t)) := by
  simp only [joined1008,Body.add_shift,Body.sum_shift,Body.shift_tap,Body.comap_shift,up_add]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.joined1008
#print axioms Erdos366.Skeleton.Neutral.sep1008
#print axioms Erdos366.Skeleton.Neutral.translate1008
