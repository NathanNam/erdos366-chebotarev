import AE21Vector

namespace Erdos366.Primary
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Filter NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Prefix
variable {ι : Type} {u : Ultrafilter ι} {S : Series u} {I : Sector}
open Erdos366.Diagonal
variable {E : Type} [Field E] [NumberField E] {m r : ℕ}
    (x : Fin m → Fin r) (a : Fin m → Fin r → 𝓞 E) (n : ℕ)
local notation "T" => (Fin r → ModO E n)

/-- Add L_i(y) along each selected axis, leaving every other coordinate fixed. -/
def offset : T →+ T where
  toFun z := ∑ i, Pi.single (x i) (rowO E n (a i) z)
  map_zero' := by simp
  map_add' y z := by simp [Pi.single_add,Finset.sum_add_distrib]

def shear : T →+ T := AddMonoidHom.id _ + offset x a n

theorem selected (hx : Function.Injective x) (z : T) (i : Fin m) :
    shear x a n z (x i) = z (x i) + rowO E n (a i) z := by
  change z (x i) + (∑ j, (Pi.single (x j) (rowO E n (a j) z) : T)) (x i) = _
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    exact Pi.single_eq_of_ne (show x i ≠ x j from fun he => h (hx he.symm)) _
  · simp

theorem off_axis (z : T) (j : Fin r) (h : ∀ i, j ≠ x i) :
    offset x a n z j = 0 := by
  change (∑ i, (Pi.single (x i) (rowO E n (a i) z) : T)) j = _
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => Pi.single_eq_of_ne (h i) _

theorem outer_zero (z : T) (f : Fin r → 𝓞 E) (hf : Outer x f) :
    rowO E n f (offset x a n z) = 0 := by
  change (∑ j, modO n (f j) * (offset x a n z) j) = _
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : ∃ i, j = x i
  · obtain ⟨i,rfl⟩ := h
    rw [hf i,map_zero,zero_mul]
  · rw [off_axis x a n z j (not_exists.mp h),mul_zero]

end
end Erdos366.Primary
