import SK1593Basis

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


open Global366.GainLink.Packet
open scoped BigOperators
set_option maxHeartbeats 450000
set_option maxRecDepth 6000
omit [IsGalois ℚ E]
variable (T : Type) [Fintype T]

def priority1593 : Option (S ⊕ T) → ℕ
  | none => 2*d.form.priority none
  | some (.inl s) => 2*d.form.priority (some s)
  | some (.inr t) => 2*(Fintype.equivFin T t).val + 1

theorem uniquePriority1593 : Function.Injective (priority1593 d T) := by
  rintro (_|(s|u)) (_|(t|v)) h <;> simp only [priority1593] at h
  · rfl
  · have he : none = some t := d.form.unique (by omega)
    contradiction
  · omega
  · have he : some s = none := d.form.unique (by omega)
    contradiction
  · have he : some s = some t := d.form.unique (by omega)
    rw [Option.some.inj he]
  · omega
  · omega
  · omega
  · have he : (Fintype.equivFin T u).val = (Fintype.equivFin T v).val := by omega
    rw [(Fintype.equivFin T).injective (Fin.ext he)]

theorem oldPriority1593 (i : Coord n S) :
    priority1593 d T (block (old1593 T i)) = 2*d.form.priority (block i) := by
  cases i <;> rfl

def form1593 : Triangular (system1593 d T) x y where
  priority := priority1593 d T
  unique := uniquePriority1593 d T
  c := d.form.c
  d := d.form.d
  unimodular := d.form.unimodular
  later := by
    intro g u hu i hi j hij
    rcases parts1593 T i with ⟨i,rfl⟩|⟨t,rfl⟩
    · rw [orderOld1593] at hi
      rcases parts1593 T j with ⟨j,rfl⟩|⟨t,rfl⟩
      · rw [oldPriority1593,oldPriority1593] at hij
        change final1593 T (d.rows.finalRows g u) (old1593 T i) (old1593 T j) = _
        rw [finalOld1593,liftOld1593]
        exact d.form.later g u hu i hi j (by omega)
      · change final1593 T (d.rows.finalRows g u) (old1593 T i) (.inr (.inr t)) = _
        rw [finalOld1593]
        rfl
    · exact (lt_irrefl (0:ℕ) hi).elim
  scalar := by
    intro g u hu s hs
    rcases s with s|t
    · exact d.form.scalar g u hu s hs
    · exact (lt_irrefl (0:ℕ) hs).elim
  leading := by
    intro g u hu i hi j
    exact d.form.leading g u hu i hi j

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.priority1593
#print axioms Erdos366.Skeleton.Neutral.uniquePriority1593
#print axioms Erdos366.Skeleton.Neutral.oldPriority1593
#print axioms Erdos366.Skeleton.Neutral.form1593
