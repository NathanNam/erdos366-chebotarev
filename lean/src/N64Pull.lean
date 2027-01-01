import N64Kernel
import N64AlgReduce

namespace Erdos366.Drop
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R] (C : Coeff u R X)
variable {r s t : Type} [Fintype r] [Fintype s] [Fintype t]
variable {p : Nat.Primes} {z : Tilt p} {n : ℕ}
variable (B : Coeff u (prism p).A X) {F : BProbe L I X}
variable {U W : Submodule (Trunc p z n) (r → (Trunc p z n))}

variable {B} {a : ℝ} (H : Model B F z n a)
variable (hu : U.FG) (hw : W.FG)

theorem matrix_kills {Q : BProbe L I (V r X)} (hq : Q ≤ copies r F)
    (M : Matrix r s (prism p).A) (H : Model B F z n a) :
    Q.pull (actM B M) ≤ ⊥ ↔ liftU (LinearMap.range (redMatrix p z n M)) ≤ killed B Q := by
  rw [lift_range_le M _ (floor_kills H hq)]
  simp_rw [← killed_map B Q M]
  constructor
  · intro hh w
    rw [killed_iff,le_bot_iff.mp hh,BProbe.pull_bot]
  · exact fun hh => (BProbe.cap_eq_zero.mp (all_zero B _ hh)).le

theorem cut_range (M : Matrix r s (prism p).A) :
    cutBy H (fg_range (redMatrix p z n M)) = correction (copies r F) (actM B M) := by
  apply le_antisymm
  · rw [le_correction]
    exact ⟨cut_le H _,(matrix_kills (cut_le H _) M H).mpr (cut_kill H _)⟩
  · obtain ⟨he,hk⟩ := (le_correction (correction (copies r F) (actM B M)) _ _).mp le_rfl
    exact (cut_test H _ _).mpr ⟨he,(matrix_kills he M H).mp hk⟩

theorem correction_sum (M : Matrix r s (prism p).A) :
    correction (cutBy H hu) (actM B M) =
      cutBy H (hu.sup (fg_range (redMatrix p z n M))) := by
  rw [cut_sum H hu (fg_range (redMatrix p z n M)),cut_range H M]
  apply le_antisymm
  · obtain ⟨he,hk⟩ := (le_correction (correction (cutBy H hu) (actM B M)) _ _).mp le_rfl
    exact le_inf he ((le_correction ..).mpr ⟨he.trans (cut_le H hu),hk⟩)
  · exact (le_correction ..).mpr ⟨inf_le_left,((le_correction ..).mp inf_le_right).2⟩

theorem pull_cut (M : Matrix r s (prism p).A) :
    (cutBy H hu).pull (actM B M) = cutBy H (fg_preimage H.ne hu (redMatrix p z n M)) := by
  apply BProbe.eq_of_cap_le
  · rw [cut_test]
    refine ⟨(BProbe.pull_mono _ (cut_le H hu)).trans (map_le B H.stable M),?_⟩
    intro w hw
    rw [killed_map]
    apply cut_kill H hu
    rw [lift_iff,red_mulVec]
    exact (lift_iff w).mp hw
  · have he := cap_correction (cutBy H hu) (actM B M)
    rw [correction_sum H hu M,cut_cost,cut_cost,length_preimage H.ne hu (redMatrix p z n M),
      add_mul] at he
    rw [cut_cost]
    linarith

end
end Erdos366.Drop
