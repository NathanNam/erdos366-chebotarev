import AC21Jets
import AE21Shift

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

theorem shear_onto (ha : ∀ i, Outer x (a i)) :
    Function.Surjective (shear x a n) := by
  intro z
  have square_zero : offset x a n (offset x a n z) = 0 := by
    change (∑ i, Pi.single (x i) (rowO E n (a i) (offset x a n z))) = (0 : T)
    exact Finset.sum_eq_zero fun i _ => by rw [outer_zero x a n z (a i) (ha i)]; simp
  refine ⟨z - offset x a n z,?_⟩
  change z - offset x a n z + offset x a n (z - offset x a n z) = z
  rw [map_sub,square_zero,sub_zero,sub_add_cancel]

theorem outer_fixed (f : Fin r → 𝓞 E) (hf : Outer x f) (z : T) :
    row (dvd_refl n) f (shear x a n z) = row (dvd_refl n) f z := by
  rw [self_row,self_row]
  change rowO E n f (z + offset x a n z) = _
  rw [map_add,outer_zero x a n z f hf,add_zero]

theorem difference_fixed (hx : Function.Injective x) (ha : ∀ i, Outer x (a i))
    (i : Fin m) (z : T) :
    row (dvd_refl n) (difference x a i) (shear x a n z) = row (dvd_refl n) (axis E x i) z := by
  have ho := outer_fixed x a n _ (ha i) z
  rw [self_row,self_row] at ho
  rw [self_row,minus_row,selected x a n hx,ho,add_sub_cancel_right,self_row,axis_row]

theorem lifted_eq (hx : Function.Injective x) (i : Fin m) :
    (read_coord (ModO E n) (x i)).comp (shear x a n) = rowO E n (lifted x a i) := by
  apply AddMonoidHom.ext; intro z
  exact (selected x a n hx z i).trans (plus_row x a n i z).symm

end
end Erdos366.Primary
