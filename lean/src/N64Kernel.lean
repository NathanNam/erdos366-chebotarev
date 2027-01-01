import N64Sharp
import N64AlgMap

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

def cutBy (H : Model B F z n a) (hu : U.FG) : BProbe L I (V r X) :=
  (exists_kernel H hu).choose

theorem cut_cost :
    (cutBy H hu).cap = dlength p z n ((r → (Trunc p z n)) ⧸ U) * a :=
  (exists_kernel H hu).choose_spec.1

theorem cut_test (Q : BProbe L I (V r X)) :
    Q ≤ cutBy H hu ↔ Q ≤ copies r F ∧ liftU U ≤ killed B Q :=
  (exists_kernel H hu).choose_spec.2 Q

theorem cut_le : cutBy H hu ≤ copies r F :=
  ((cut_test H hu _).mp le_rfl).1

theorem cut_kill : liftU U ≤ killed B (cutBy H hu) :=
  ((cut_test H hu _).mp le_rfl).2

theorem cut_anti (h : U ≤ W) : cutBy H hw ≤ cutBy H hu :=
  (cut_test H hu _).mpr ⟨cut_le H hw,(lift_mono h).trans (cut_kill H hw)⟩

theorem cut_sum : cutBy H (hu.sup hw) = cutBy H hu ⊓ cutBy H hw := by
  apply le_antisymm (le_inf (cut_anti H hu _ le_sup_left) (cut_anti H hw _ le_sup_right))
  rw [cut_test,lift_sup]
  exact ⟨inf_le_left.trans (cut_le H hu),sup_le
    ((cut_kill H hu).trans (reverse_kill B inf_le_left))
    ((cut_kill H hw).trans (reverse_kill B inf_le_right))⟩

theorem cut_intersection :
    cutBy H (fg_meet H.ne hu hw) = cutBy H hu ⊔ cutBy H hw := by
  symm
  apply BProbe.eq_of_cap_le (sup_le (cut_anti H _ hu inf_le_left) (cut_anti H _ hw inf_le_right))
  have h := BProbe.cap_modular (cutBy H hu) (cutBy H hw)
  rw [← cut_sum H hu hw,cut_cost,cut_cost,cut_cost,← add_mul,
    length_lattice H.ne hu hw,add_mul] at h
  rw [cut_cost]
  linarith

end
end Erdos366.Drop
