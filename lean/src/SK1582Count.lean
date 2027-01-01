import SK1558End
import CA77Bands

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


open Erdos366.QuotientTerm
open Erdos366.CoordinateGate Erdos366.RawPacket Finset

omit [Fintype L] in
theorem integerTotal1582 (w : L → ℕ) (t : Tree L Unit) :
    (Erdos366.CoordinateGate.total w t:ℝ) = Erdos366.ShadowHeight.total (fun i => (w i:ℝ)) t := by
  induction t with
  | leaf => rfl
  | node _ _ _ _ hl hr =>
    rw [Erdos366.CoordinateGate.total, Nat.cast_add, hl, hr, Erdos366.ShadowHeight.total]

theorem leafCount1582 (w : L → ℕ) (t : Tree L Unit)
    (sep : Erdos366.SameGate.Separate t) (all : ∀ l, occurs l t) :
    Erdos366.CoordinateGate.total w t = ∑ l, w l := by
  have h := (integerTotal1582 w t).trans (sum1558 sep all _)
  exact_mod_cast h

theorem setCover1582 (w : L → ℕ) (t : Tree L Unit)
    (sep : Erdos366.SameGate.Separate t) (all : ∀ l, occurs l t)
    (Q : L → Band → Prop) (n : ℕ)
    (lo : n ≤ ∑ l, w l) (hi : ∀ l, w l ≤ 1) (h : ∀ l, 0 < w l → ∃ B, Q l B) :
    ∃ B : L → Band,
      n ≤ Erdos366.CoordinateGate.total w t ∧ Erdos366.CoordinateGate.total w t ≤ max 1 (Fintype.card L) ∧
      ∀ l, 0 < w l → Q l (B l) ∧ w l = 1 := by
  let B := fun l => if h₁ : 0 < w l then (h l h₁).choose else default
  refine ⟨B,?_,?_,?_⟩
  · rwa [leafCount1582 w t sep all]
  · rw [leafCount1582 w t sep all]
    have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun l _ => hi l)
    simp only [sum_const,card_univ,smul_eq_mul,mul_one] at hsum
    exact hsum.trans (le_max_right _ _)
  · intro l hl
    rw [show B l = _ from dite_eq_left hl]
    exact ⟨(h l hl).choose_spec,le_antisymm (hi l) hl⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.integerTotal1582
#print axioms Erdos366.Skeleton.Neutral.leafCount1582
#print axioms Erdos366.Skeleton.Neutral.setCover1582
