import SK175Selected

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

open WindowPrice
variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

/-- The first coordinate of the y alphabet, on its reserve copy. -/
def reserveCol187 : Alphabet d := .inr (.inr (.inr (.inl 0)))

def firstIdx187 : Fin (Count d) :=
  ⟨0,Fintype.card_pos_iff.mpr ⟨reserveCol187 d⟩⟩

/-- A permutation with a specified first letter. -/
def reserveOrder187 : Fin (Count d) ≃ Alphabet d :=
  let e := (Fintype.equivFin (Alphabet d)).symm
  e.trans (Equiv.swap (e (firstIdx187 d)) (reserveCol187 d))

theorem reserveFirst187 : reserveOrder187 d (firstIdx187 d) = reserveCol187 d := by
  simp only [reserveOrder187,Equiv.trans_apply,Equiv.swap_apply_left]

def reserveRows187 : Rows d := Matrix.of fun i j =>
  if reserveOrder187 d i = j then 1 else 0

def reserveIncr187 (i : Fin (Count d)) : ℝ :=
  if i = firstIdx187 d then 1 else 0

theorem reserveMul187 (x : Alphabet d → 𝓞 E) (i : Fin (Count d)) :
    (reserveRows187 d).mulVec x i = x (reserveOrder187 d i) := by
  simp [Matrix.mulVec,dotProduct,reserveRows187]

theorem reserveBij187 : Function.Bijective (reserveRows187 d).mulVec := by
  constructor
  · intro u v h
    funext j
    obtain ⟨i,rfl⟩ := (reserveOrder187 d).surjective j
    rw [← reserveMul187 d u i,← reserveMul187 d v i,h]
  · intro y
    refine ⟨fun a => y ((reserveOrder187 d).symm a),?_⟩
    funext i
    rw [reserveMul187,Equiv.symm_apply_apply]

theorem reserveBound187 (G : ℕ) :
    boundedEntries (reserveRows187 d) (Real.exp ((G:ℝ)^2)) := by
  intro i j σ
  simp only [reserveRows187,Matrix.of_apply]
  split
  · simp
  · simpa using (Real.exp_pos ((G:ℝ)^2)).le

theorem reserveAnti187 : Antitone (reserveIncr187 d) := by
  intro i j hij
  by_cases hj : j = firstIdx187 d
  · subst j
    have hi : i = firstIdx187 d := Fin.ext (Nat.eq_zero_of_le_zero hij)
    exact le_of_eq (congrArg _ hi.symm)
  simp only [reserveIncr187,ite_eq_right hj]
  split <;> norm_num

theorem reserveIcc187 : ∀ i, 0 ≤ reserveIncr187 d i ∧ reserveIncr187 d i ≤ 1 := by
  intro i
  unfold reserveIncr187
  split <;> norm_num

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reserveCol187
#print axioms Erdos366.Skeleton.Neutral.firstIdx187
#print axioms Erdos366.Skeleton.Neutral.reserveOrder187
#print axioms Erdos366.Skeleton.Neutral.reserveFirst187
#print axioms Erdos366.Skeleton.Neutral.reserveRows187
#print axioms Erdos366.Skeleton.Neutral.reserveIncr187
#print axioms Erdos366.Skeleton.Neutral.reserveMul187
#print axioms Erdos366.Skeleton.Neutral.reserveBij187
#print axioms Erdos366.Skeleton.Neutral.reserveBound187
#print axioms Erdos366.Skeleton.Neutral.reserveAnti187
#print axioms Erdos366.Skeleton.Neutral.reserveIcc187
