import SK1403End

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
variable {A D : Type} [Fintype D] {n : ℕ} (ι : A → D) (k : Fin (n+1))
set_option maxHeartbeats 4500000
set_option maxRecDepth 26000

abbrev Missing1404 {A D : Type} [Fintype D] (ι : A → D) {n : ℕ} (k : Fin (n+1)) :=
  {c : A × Shell901 D n // c.2.val (ι c.1) < n-k.val}

def divide1404 : (Missing1404 ι k ⊕ (Shell901 D k.val × A)) ≃ (A × Shell901 D n) where
  toFun := Sum.elim Subtype.val (fun z => (z.2,(column917 k z.1 (ι z.2)).2))
  invFun c := if h : c.2.val (ι c.1) < n-k.val then .inl ⟨c,h⟩
    else .inr (⟨(place911 (ι c.1,c.2) k.val).val,
      level911 (ι c.1,c.2) k.val (Nat.le_of_lt_succ k.isLt) (le_of_not_gt h)⟩,c.1)
  left_inv y := by
    rcases y with c|⟨x,i⟩
    · dsimp only [Sum.elim_inl]
      split
      · rfl
      exact (‹¬ _› c.property).elim
    dsimp only [Sum.elim_inr]
    split
    · exact ((not_lt.mpr (live917 k x (ι i))) ‹_›).elim
    apply congrArg Sum.inr
    apply Prod.ext
    · exact Subtype.ext (recover917 k x (ι i))
    · rfl
  right_inv c := by
    dsimp only
    split
    · rfl
    exact Prod.ext rfl (origin911 (ι c.1,c.2) k.val)

def miss1404 (c : Missing1404 ι k) : Missing917 D k :=
  ⟨(ι c.val.1,c.val.2),c.property⟩

theorem inj1404 (hi : Function.Injective ι) : Function.Injective (miss1404 ι k) := by
  intro c d h
  have e := congrArg Subtype.val h
  have h₂ := congrArg Prod.snd e
  exact Subtype.ext (Prod.ext (hi (congrArg Prod.fst e)) h₂)

theorem commute1404 (y : Missing1404 ι k ⊕ (Shell901 D k.val × A)) :
    (ι (divide1404 ι k y).1,(divide1404 ι k y).2) =
      divide917 k (Sum.map (miss1404 ι k) (Prod.map id ι) y) := by
  cases y <;> rfl

variable {B : Type} (U : B → Type) [Fintype B] [∀ b, Fintype (U b)]

def whole1404 : (Σ b, Missing1404 (Sigma.mk b : U b → Σ b, U b) k) ≃
    Missing917 (Σ b, U b) k where
  toFun z := miss1404 (Sigma.mk z.1) k z.2
  invFun c := ⟨c.val.1.1,⟨(c.val.1.2,c.val.2),c.property⟩⟩
  left_inv z := by rcases z with ⟨b,⟨⟨i,x⟩,h⟩⟩; rfl
  right_inv c := by rcases c with ⟨⟨⟨b,i⟩,x⟩,h⟩; rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Missing1404
#print axioms Erdos366.Skeleton.Neutral.divide1404
#print axioms Erdos366.Skeleton.Neutral.miss1404
#print axioms Erdos366.Skeleton.Neutral.inj1404
#print axioms Erdos366.Skeleton.Neutral.commute1404
#print axioms Erdos366.Skeleton.Neutral.whole1404
