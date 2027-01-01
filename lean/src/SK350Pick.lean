import SK350Grid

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


open Finset
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
set_option maxHeartbeats 950000

abbrev Cell350 (J : Type) [Fintype J] := Fin (Fintype.card J + 1)

def lift350 (a : Cell350 J) : ℂ := (2:ℂ)*a.val

theorem pick350 (r : J → I) (f : J → (I → ℂ) → ℂ) (z : J → ℂ)
    (h : ∀ j, (∀ x, ‖z j‖ ≤ ‖f j x‖) ∨
      (∀ x y : I → ℂ, (∀ i, i ≠ r j → x i = y i) →
        f j x - f j y = (x (r j) - y (r j)) * z j)) :
    ∃ a : I → Cell350 J, ∀ j, ‖z j‖ ≤ ‖f j (lift350 ∘ a)‖ := by
  let bad := fun j (a : I → Cell350 J) => ‖f j (lift350 ∘ a)‖ < ‖z j‖
  have hh : Fintype.card J < Fintype.card (Cell350 J) := by
    unfold Cell350
    rw [Fintype.card_fin]
    exact Nat.lt_succ_self _
  suffices ∃ a, ∀ j, ¬ bad j a by
    obtain ⟨a,ha⟩ := this
    exact ⟨a,fun j => le_of_not_gt (ha j)⟩
  refine grid350 hh r bad ?_
  intro j a b ha hb he
  funext i
  by_cases hi : i = r j
  · subst i
    by_contra hn
    rcases h j with hg|hg
    · exact (hg _).not_gt ha
    have hd := hg (lift350 ∘ a) (lift350 ∘ b) (fun l hl => congrArg lift350 (he l hl))
    have hu := norm_sub_le (f j (lift350 ∘ a)) (f j (lift350 ∘ b))
    rw [hd] at hu
    have ht := (apart350 (mt Fin.ext hn) (z j)).trans hu
    exact (not_lt.mpr ht) (by rw [two_mul];exact add_lt_add ha hb)
  exact he i hi

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Cell350
#print axioms Erdos366.Skeleton.Neutral.lift350
#print axioms Erdos366.Skeleton.Neutral.pick350
