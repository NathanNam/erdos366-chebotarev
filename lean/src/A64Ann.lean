import C64Kernel
import OAI.NumberTheory.Beal.Jets.WittGerm
import OAI.NumberTheory.Beal.JetBounds.Coefficients

namespace Erdos366.Action
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone Erdos366.Columns
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R]
variable (φ : R →+* GermRing u.toFilter X)

omit [∀ i, Finite (X i)] in
theorem lift_rep : ∃ C : Coeff u R X, ∀ x, GermRing.mk _ (C.rep x) = φ x := by
  choose f hf using fun x => GermRing.surj _ (φ x)
  exact ⟨⟨f,(GermRing.eq (y := 1)).mp (by rw [hf,map_one,map_one]),
    fun a b => (GermRing.eq (y := f a + f b)).mp (by rw [hf,map_add,map_add,hf,hf]),
    fun a b => (GermRing.eq (y := f a * f b)).mp (by rw [hf,map_mul,map_mul,hf,hf])⟩,hf⟩

def chooseRep : Coeff u R X := (lift_rep φ).choose

omit [∀ i, Finite (X i)] in
theorem represents (a : R) : GermRing.mk _ ((chooseRep φ).rep a) = φ a :=
  (lift_rep φ).choose_spec a

theorem star_of_eq (P : BProbe L I X) {a : R} {z : ∀ i, X i}
    (h : φ a = GermRing.mk _ z) :
    (chooseRep φ).star a P = P.pull (mult z) := by
  apply BProbe.pull_congr
  filter_upwards [GermRing.eq.mp ((represents φ a).trans h)] with i hi x
  simp [Coeff.act_apply,hi,mult]

variable (C : Coeff u R X)

def ann (P : BProbe L I X) : Ideal R where
  carrier := {a | C.star a P = ⊥}
  zero_mem' := C.star_zero _
  add_mem' := by
    intro a b ha hb
    change C.star a P = ⊥ at ha
    change C.star b P = ⊥ at hb
    exact le_bot_iff.mp ((C.star_add a b P).trans (sup_le ha.le hb.le))
  smul_mem' := fun a b hb => C.kill_dvd (a := b) (P := P) hb (dvd_mul_left b a)

theorem mem_ann (P : BProbe L I X) (a : R) : a ∈ ann C P ↔ C.star a P = ⊥ := Iff.rfl

theorem reverse_ann {P Q : BProbe L I X} (h : P ≤ Q) : ann C Q ≤ ann C P :=
  fun _ ha => C.kill_down h ha

end
end Erdos366.Action
