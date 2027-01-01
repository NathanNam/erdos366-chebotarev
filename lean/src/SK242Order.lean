import SK232End
import SK212End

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
variable {C D Y : Type} [Fintype C] [Fintype D] [Fintype Y]
  (e : C ⊕ D ≃ Y) (r : Fin (Fintype.card C) ⊕ D ≃ Fin (Fintype.card Y))
  (M : Matrix (Fin (Fintype.card C)) C (𝓞 E))

/-- Enumerate the retained rows in the original order. No order
on the omitted positions is part of the hypothesis. -/
theorem order242 (e : C ⊕ D ≃ Y) :
    ∃ r : Fin (Fintype.card C) ⊕ D ≃ Fin (Fintype.card Y),
      StrictMono (fun i => r (.inl i)) ∧ ∀ i j, r (.inl i) < r (.inr j) := by
  have hc : Fintype.card C + Fintype.card D = Fintype.card Y := by
    rw [← Fintype.card_sum,Fintype.card_congr e]
  let r := (Equiv.sumCongr (Equiv.refl (Fin (Fintype.card C))) (Fintype.equivFin D)).trans
    (finSumFinEquiv.trans (finCongr hc))
  refine ⟨r,?_,?_⟩
  · intro i j hij
    change i.val < j.val
    exact hij
  intro i j
  change i.val < Fintype.card C + (Fintype.equivFin D j).val
  exact i.isLt.trans_le (Nat.le_add_right _ _)

omit [Fintype D] in
theorem depths242 (hr : StrictMono (fun i => r (.inl i)))
    (hl : ∀ i j, r (.inl i) < r (.inr j)) {H : ℝ} (hH : 0 ≤ H)
    (h : Fin (Fintype.card C) → ℝ) (ha : Antitone h) (hb : ∀ i, 0 ≤ h i ∧ h i ≤ H) :
    let k := Sum.elim h (fun _ : D => (0:ℝ)) ∘ r.symm
    Antitone k ∧ ∀ i, 0 ≤ k i ∧ k i ≤ H := by
  intro k
  have inl (i) : k (r (.inl i)) = h i := by simp [k]
  have inr (i) : k (r (.inr i)) = 0 := by simp [k]
  constructor
  · intro i j he
    obtain ⟨i|i,rfl⟩ := r.surjective i <;> obtain ⟨j|j,rfl⟩ := r.surjective j
    · rw [inl,inl]
      exact ha (hr.le_iff_le.mp he)
    · rw [inr,inl]
      exact (hb _).1
    · exact ((hl j i).not_ge he).elim
    rw [inr,inr]
  intro i
  obtain ⟨i|i,rfl⟩ := r.surjective i
  · rw [inl]
    exact hb i
  rw [inr]
  exact ⟨le_rfl,hH⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.order242
#print axioms Erdos366.Skeleton.Neutral.depths242
