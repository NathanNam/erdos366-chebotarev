import SK175Selected
import AC21Meet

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

open Erdos366.Prefix
variable {ι : Type} {u : Ultrafilter ι} {T : Series u} {I : Sector}
  {X Y : Type} [Finite X] [AddCommGroup X] [Finite Y] [AddCommGroup Y]

/-- Carry the lower bound from the ordered clause to actual tuple probes.
Only the three comparisons are needed. There is no assumption that
pullback commutes with meets. -/
theorem move178 (a : Plane) (f : X →+ Y) (hf : Function.Surjective f)
    (B M A D : Probe T I (fun _ => Y)) (R J W Q : Probe T I (fun _ => X))
    (hb : Probe.tap a ≤ B) (hr : B.pull a (fun _ => f) = R)
    (hj : M.pull a (fun _ => f) ≤ J) (hw : A.pull a (fun _ => f) ≤ W)
    (hq : D.pull a (fun _ => f) ≤ Q) :
    (triple B M A D).cap a - B.cap a ≤ (triple R J W Q).len - R.len := by
  have ht : Probe.tap a ≤ triple B M A D :=
    hb.trans (le_inf (pair_above B M A) le_sup_left)
  have hm : (triple B M A D).pull a (fun _ => f) ≤ triple R J W Q := by
    have branch (V : Probe T I (fun _ => Y)) (V' : Probe T I (fun _ => X))
        (h : triple B M A D ≤ B ⊔ V) (h' : V.pull a (fun _ => f) ≤ V') :
        (triple B M A D).pull a (fun _ => f) ≤ R ⊔ V' := by
      refine (Probe.pull_mono _ h).trans ?_
      rw [Probe.pull_sup,hr]
      exact sup_le_sup le_rfl h'
    exact le_inf (le_inf (branch M J (inf_le_left.trans inf_le_left) hj)
      (branch A W (inf_le_left.trans inf_le_right) hw)) (branch D Q inf_le_right hq)
  have hs : ∀ᶠ _ in (u : Filter ι), Function.Surjective f := .of_forall fun _ => hf
  rw [← Probe.cap_pull_of_surjective (fun _ => f) _ ht hs,
    ← Probe.cap_pull_of_surjective (fun _ => f) _ hb hs,hr,
    Probe.cap,Probe.cap,sub_sub_sub_cancel_right]
  exact sub_le_sub (Probe.len_mono hm) le_rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.move178
