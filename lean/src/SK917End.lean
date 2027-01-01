import SK912End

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


open Finset Sensor WindowPrice
variable {D : Type} [Fintype D] {n : ℕ} (k : Fin (n+1))
set_option maxHeartbeats 4500000
set_option maxRecDepth 26000


abbrev Missing917 (D : Type) [Fintype D] {n : ℕ} (k : Fin (n+1)) :=
  {c : Column911 D n // c.2.val c.1 < n-k.val}

def lift917 (x : Shell901 D k.val) : Simplex901 D n :=
  ⟨x.val,x.property.le.trans (Nat.le_of_lt_succ k.isLt)⟩

def column917 (x : Shell901 D k.val) (i : D) : Column911 D n := (i,last904 i (lift917 k x))

theorem live917 (x : Shell901 D k.val) (i : D) :
    n-k.val ≤ (column917 k x i).2.val (column917 k x i).1 := by
  simp only [column917,last904,lift917,Pi.add_apply,axis904,ite_true,x.property]
  exact Nat.le_add_left _ _

theorem recover917 (x : Shell901 D k.val) (i : D) :
    (place911 (column917 k x i) k.val).val = x.val := by
  simp only [place911,along904,min_eq_left (live917 k x i)]
  funext j
  simp [column917,last904,lift917,x.property]

theorem slots917 (x : Shell901 D k.val) (i : D) (I : D → Band) (g : Factor) (t : ℝ) :
    edge912 I g t (column917 k x i) k.val = (slot905 I g x.val i).lo ∧
    edge912 I g t (column917 k x i) (k.val+1) = (slot905 I g x.val i).hi := by
  have he := active912 I g t (column917 k x i) k.val (Nat.le_of_lt_succ k.isLt) (live917 k x i)
  rw [recover917] at he
  exact he

def divide917 : (Missing917 D k ⊕ (Shell901 D k.val × D)) ≃ Column911 D n where
  toFun := Sum.elim Subtype.val (fun z => column917 k z.1 z.2)
  invFun c := if h : c.2.val c.1 < n-k.val then .inl ⟨c,h⟩
    else .inr (⟨(place911 c k.val).val,level911 c k.val (Nat.le_of_lt_succ k.isLt) (le_of_not_gt h)⟩,c.1)
  left_inv y := by
    rcases y with c|⟨x,i⟩
    · dsimp only [Sum.elim_inl]
      split
      · rfl
      exact (‹¬ _› c.property).elim
    dsimp only [Sum.elim_inr]
    split
    · exact ((not_lt.mpr (live917 k x i)) ‹_›).elim
    apply congrArg Sum.inr
    apply Prod.ext
    · exact Subtype.ext (recover917 k x i)
    · rfl
  right_inv c := by
    dsimp only
    split
    · rfl
    exact Prod.ext rfl (origin911 c k.val)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Missing917
#print axioms Erdos366.Skeleton.Neutral.lift917
#print axioms Erdos366.Skeleton.Neutral.column917
#print axioms Erdos366.Skeleton.Neutral.live917
#print axioms Erdos366.Skeleton.Neutral.recover917
#print axioms Erdos366.Skeleton.Neutral.slots917
#print axioms Erdos366.Skeleton.Neutral.divide917
