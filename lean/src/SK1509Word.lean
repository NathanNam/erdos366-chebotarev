import SK1500End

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


open scoped BigOperators

def put1509 {G : ℕ} {β : Type} (j : ℕ) (u : Fin (G-1) → β) (b : β) (i : Fin G) : β :=
  if i.val < j then
    if hi : i.val < G-1 then u ⟨i.val,hi⟩ else b
  else if i.val = j then b
  else if hi : i.val-1 < G-1 then u ⟨i.val-1,hi⟩ else b

theorem putHere1509 {G : ℕ} {β : Type} (j : Fin G) (u : Fin (G-1) → β) (b : β) :
    put1509 j.val u b j = b := by
  simp [put1509]

theorem putSwap1509 {G : ℕ} {β : Type} (j : Fin (G-1)) (u v : Fin (G-1) → β)
    (b c : β) (h : ∀ i, i ≠ j → u i = v i) (hb : v j = b) (hc : u j = c) :
    put1509 j.val u b = put1509 (j.val+1) v c := by
  funext i
  unfold put1509
  by_cases lo : i.val < j.val
  · have hh : i.val < G-1 := by omega
    rw [ite_eq_left lo,ite_eq_left (show i.val < j.val+1 by omega),dite_eq_left hh,dite_eq_left hh]
    exact h ⟨i.val,hh⟩ (fun he => lo.ne (congrArg Fin.val he))
  by_cases here : i.val = j.val
  · have hh : i.val < G-1 := by omega
    rw [ite_eq_right lo,ite_eq_left here,ite_eq_left (show i.val < j.val+1 by omega),dite_eq_left hh]
    exact (congrArg v (Fin.ext here : (⟨i.val,hh⟩ : Fin (G-1)) = j) |>.trans hb).symm
  have hh : i.val-1 < G-1 := by omega
  rw [ite_eq_right lo,ite_eq_right here,dite_eq_left hh,ite_eq_right (show ¬ i.val < j.val+1 by omega)]
  by_cases next : i.val = j.val+1
  · rw [ite_eq_left next]
    exact (congrArg u (show (⟨i.val-1,hh⟩ : Fin (G-1)) = j from
      Fin.ext (by dsimp; omega))).trans hc
  rw [ite_eq_right next,dite_eq_left hh]
  exact h ⟨i.val-1,hh⟩ (by intro he; have h' := congrArg Fin.val he; dsimp at h'; omega)

theorem putSum1509 {G : ℕ} {β : Type} (j : Fin G) (u : Fin (G-1) → β) (b : β) (h : β → ℝ) :
    ∑ i, h (put1509 j.val u b i) = (∑ k, h (u k)) + h b := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), putHere1509]
  apply congrArg (· + h b)
  symm
  let e (k : Fin (G-1)) : Fin G :=
    ⟨if k.val < j.val then k.val else k.val+1,by split <;> omega⟩
  refine Finset.sum_bij (fun k _ => e k) ?_ ?_ ?_ ?_
  · intro k _
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    intro eq
    have he := congrArg Fin.val eq
    dsimp only [e] at he
    split at he <;> omega
  · intro k _ l _ eq
    apply Fin.ext
    have he := congrArg Fin.val eq
    dsimp only [e] at he
    split_ifs at he <;> omega
  · intro i hi
    have hne : i.val ≠ j.val := fun he => (Finset.mem_erase.mp hi).1 (Fin.ext he)
    by_cases hl : i.val < j.val
    · refine ⟨⟨i.val,by omega⟩,Finset.mem_univ _,Fin.ext ?_⟩
      dsimp only [e]
      rw [ite_eq_left hl]
    · refine ⟨⟨i.val-1,by omega⟩,Finset.mem_univ _,Fin.ext ?_⟩
      dsimp only [e]
      split <;> omega
  · intro k _
    by_cases hl : k.val < j.val
    · simp only [put1509,e,ite_eq_left hl,dite_eq_left k.isLt]
    · simp only [put1509,e,ite_eq_right hl,ite_eq_right (show ¬ k.val+1 < j.val by omega),
        ite_eq_right (show ¬ k.val+1 = j.val by omega),Nat.add_sub_cancel,dite_eq_left k.isLt]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.put1509
#print axioms Erdos366.Skeleton.Neutral.putHere1509
#print axioms Erdos366.Skeleton.Neutral.putSwap1509
#print axioms Erdos366.Skeleton.Neutral.putSum1509
