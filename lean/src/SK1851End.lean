import SK1837End
import DD12Final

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


open Filter Real NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.RunFactors (Closing Singles Slot Frame)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns
open Erdos366.QuotientTerm Erdos366.DigitPrice Erdos366.DigitLifts
open scoped NumberField
variable {k e : ℕ} (B : Board L E G k e) (s : Fin (k+1))

omit [IsGalois ℚ E] [Fintype L]

def order1851 : Fin e ≃ Gal(E/ℚ) := (Fin.revPerm : Fin e ≃ Fin e).trans B.enum.symm

def slot1851 (b : Block B s) (i : Fin e) : Steps B s :=
  index B s (some (b,order1851 B i))

def offset1851 (b : Block B s) : ℕ := (slot1851 B s b ⟨0,B.he⟩).val

theorem order_index1851 (i : Fin e) : B.enum (order1851 B i) = i.rev := by
  exact B.enum.apply_symm_apply i.rev

theorem time1851 (b : Block B s) (i : Fin e) :
    (slot1851 B s b i).val = offset1851 B s b + i.val := by
  have h := (serial B s (b,order1851 B i)).isLt
  have h₀ := (serial B s (b,order1851 B ⟨0,B.he⟩)).isLt
  simp only [offset1851,slot1851,index_some,Fin.val_rev,Fin.val_succ,serial_value,
    order_index1851] at h h₀ ⊢
  omega

theorem earlier1851 (b : Block B s) (i : Fin e) :
    (slot1851 B s b i).val < count B s := by
  have h := earlier_single B s (b,order1851 B i)
  rw [index_last] at h
  exact h

theorem either1851 (d : Steps B s) :
    d = index B s none ∨ ∃ (b : Block B s) (i : Fin e), d = slot1851 B s b i := by
  obtain ⟨u,rfl⟩ := (index B s).surjective d
  rcases u with _ | ⟨b,g⟩
  · exact Or.inl rfl
  obtain ⟨i,rfl⟩ := (order1851 B).surjective g
  exact Or.inr ⟨b,i,rfl⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.order1851
#print axioms Erdos366.Skeleton.Neutral.slot1851
#print axioms Erdos366.Skeleton.Neutral.offset1851
#print axioms Erdos366.Skeleton.Neutral.order_index1851
#print axioms Erdos366.Skeleton.Neutral.time1851
#print axioms Erdos366.Skeleton.Neutral.earlier1851
#print axioms Erdos366.Skeleton.Neutral.either1851
