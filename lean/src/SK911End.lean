import SK905End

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
variable {D : Type} [Fintype D] {n : ℕ} (I : D → Band) (g : Factor)
set_option maxHeartbeats 4500000
set_option maxRecDepth 26000

abbrev Column911 (D : Type) [Fintype D] (n : ℕ) := D × Shell901 D n

def place911 (c : Column911 D n) (k : ℕ) : Simplex901 D n :=
  along904 c.1 c.2 ⟨min (n-k) (c.2.val c.1),Nat.lt_succ_of_le (min_le_right ..)⟩

theorem origin911 (c : Column911 D n) (k : ℕ) :
    last904 c.1 (place911 c k) = c.2 := alongLast904 .. 

theorem identify911 (k : ℕ) :
    Function.Injective (fun c : Column911 D n => (c.1,place911 c k)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have hi : i = j := congrArg Prod.fst h
  subst j
  have hs : place911 (i,x) k = place911 (i,y) k := congrArg Prod.snd h
  exact Prod.ext rfl ((origin911 (i,x) k).symm.trans ((congrArg (last904 i) hs).trans (origin911 (i,y) k)))

theorem level911 (c : Column911 D n) (k : ℕ) (hk : k ≤ n) (h : n-k ≤ c.2.val c.1) :
    degree901 (place911 c k).val = k := by
  have he := distance904 c.2.val c.1 h
  rw [c.2.property] at he
  simp only [place911,along904,min_eq_left h]
  omega

theorem last911 (c : Column911 D n) : (place911 c n).val = c.2.val := by
  funext i
  simp [place911,along904,axis904]

theorem early911 (c : Column911 D n) (k : ℕ) (h : c.2.val c.1 < n-k) :
    place911 c (k+1) = place911 c k := by
  have he : c.2.val c.1 ≤ n-(k+1) := by omega
  apply Subtype.ext
  simp only [place911,along904,min_eq_right h.le,min_eq_right he]

theorem next911 (c : Column911 D n) (k : ℕ) (hk : k < n) (h : n-k ≤ c.2.val c.1) :
    (place911 c (k+1)).val = (place911 c k).val + axis904 c.1 1 := by
  have he : n-(k+1) ≤ c.2.val c.1 := by omega
  funext i
  simp only [place911,along904,min_eq_left h,min_eq_left he,Pi.sub_apply,Pi.add_apply,axis904]
  by_cases e : i = c.1
  · subst i
    simp only [ite_true]
    omega
  simp [e]

theorem seam911 (c : Column911 D n) (k : ℕ) (hk : k < n) (h : n-k ≤ c.2.val c.1) :
    (slot905 I g (place911 c k).val c.1).hi = (slot905 I g (place911 c (k+1)).val c.1).lo := by
  rw [next911 c k hk h,join905]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Column911
#print axioms Erdos366.Skeleton.Neutral.place911
#print axioms Erdos366.Skeleton.Neutral.origin911
#print axioms Erdos366.Skeleton.Neutral.identify911
#print axioms Erdos366.Skeleton.Neutral.level911
#print axioms Erdos366.Skeleton.Neutral.last911
#print axioms Erdos366.Skeleton.Neutral.early911
#print axioms Erdos366.Skeleton.Neutral.next911
#print axioms Erdos366.Skeleton.Neutral.seam911
