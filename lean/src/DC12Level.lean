import DC12Packing

namespace Erdos366.GroupOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

variable {G F W v w : ℕ} {a b : Fin G}

def widthSlots (G F : ℕ) := G^2 + F

def size (G F : ℕ) := G * widthSlots G F

theorem space_pos (a : Fin G) (F : ℕ) : 0 < widthSlots G F := by
  have h : 0 < G := Nat.zero_lt_of_lt a.isLt
  exact (Nat.pow_pos h).trans_le (Nat.le_add_right _ _)

/-- Number levels from zero. A level with larger label has smaller
indices in the phase problem. Only the unused inputs can wrap. -/
def mark (F : ℕ) (a : Fin G) (v : ℕ) : Fin (size G F) :=
  ⟨pack (widthSlots G F) a.rev.val (v % widthSlots G F),
    pack_before (Nat.mod_lt v (space_pos a F)) a.rev.isLt⟩

theorem mark_val (a : Fin G) (hv : v < widthSlots G F) :
    (mark F a v).val = pack (widthSlots G F) a.rev.val v := by
  change pack _ _ (v % _) = _
  rw [Nat.mod_eq_of_lt hv]

def owner (G F : ℕ) (j : Fin (size G F)) : Fin G :=
  let hw : 0 < widthSlots G F := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt j.isLt)
  (⟨j.val/widthSlots G F, (Nat.div_lt_iff_lt_mul hw).mpr j.isLt⟩ : Fin G).rev

theorem owner_mark (F : ℕ) (a : Fin G) (v : ℕ) :
    owner G F (mark F a v) = a := by
  have he : (mark F a v).val / widthSlots G F = a.rev.val :=
    pack_div (Nat.mod_lt v (space_pos a F))
  unfold owner
  dsimp only
  have hv : ∀ h : (mark F a v).val/widthSlots G F < G,
      (⟨(mark F a v).val/widthSlots G F,h⟩ : Fin G) = a.rev := fun _ => Fin.ext he
  rw [hv,Fin.rev_rev]

theorem reverse_level (h : a < b) (F v w : ℕ) :
    mark F b v < mark F a w := by
  have h' : b.rev.val < a.rev.val := by
    simp only [Fin.val_rev]
    omega
  exact pack_lt (Nat.mod_lt v (space_pos b F)) h'

theorem mark_lt (a : Fin G) (hv : v < widthSlots G F) (hw : w < widthSlots G F) :
    mark F a v < mark F a w ↔ v < w := by
  rw [Fin.lt_def,mark_val a hv,mark_val a hw,pack,pack,Nat.add_lt_add_iff_left]

theorem mark_eq (a : Fin G) (hv : v < widthSlots G F) (hw : w < widthSlots G F)
    (eq : mark F a v = mark F a w) : v = w := by
  have h := congrArg Fin.val eq
  rw [mark_val a hv,mark_val a hw] at h
  exact (pack_eq hv hw h).2

def candidate (F : ℕ) (a : Fin G) (j : Fin (G^2)) := mark F a j.val

theorem candidate_injective (F : ℕ) {j t : Fin (G^2)}
    (h : candidate F a j = candidate F b t) : a=b ∧ j=t := by
  unfold candidate at h
  have eq := congrArg (owner G F) h
  rw [owner_mark,owner_mark] at eq
  subst b
  exact ⟨rfl, Fin.ext (mark_eq a (by unfold widthSlots;omega) (by unfold widthSlots;omega) h)⟩

end
end Erdos366.GroupOrder
