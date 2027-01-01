import SK1140End
import SK664End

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


open Erdos366.Sim Erdos366.Noise
set_option maxHeartbeats 1900000
set_option maxRecDepth 58000
variable {I D B : Type} [Fintype D] [DecidableEq D] {N : ℕ}
    (W : Plan692 I D N)

def page1141 : (I → B) ≃ (D → Fin (N+1) → B) :=
  (Equiv.ofBijective (code662 W.bs W.e) (bijective662 W.labels)).trans
    (Equiv.piCongrRight fun _ => Equiv.arrowCongr
      (finCongr (congrArg Nat.succ W.len)) (Equiv.refl B))

theorem tail1141 (v : I → B) (i : D) :
    page1141 W v i (Fin.last N) = v (W.e i) := by
  change code662 W.bs W.e v i (Fin.cast (congrArg Nat.succ W.len).symm (Fin.last N)) = _
  rw [show Fin.cast (congrArg Nat.succ W.len).symm (Fin.last N) =
    Fin.last W.bs.length by ext; exact W.len.symm]
  exact tail662 v i

theorem interior1141 (v : I → B) (i : D) (j : Fin N) :
    page1141 W v i j.rev.castSucc = v (nodeKey W.bs W.e j.val i) := by
  let q := Fin.cast W.len.symm j
  have he : Fin.cast (congrArg Nat.succ W.len).symm j.rev.castSucc = q.rev.castSucc := by
    ext
    simp only [Fin.val_cast,Fin.val_castSucc,Fin.val_rev,q,W.len]
  change code662 W.bs W.e v i (Fin.cast (congrArg Nat.succ W.len).symm j.rev.castSucc) = _
  rw [he,page662]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.page1141
#print axioms Erdos366.Skeleton.Neutral.tail1141
#print axioms Erdos366.Skeleton.Neutral.interior1141
