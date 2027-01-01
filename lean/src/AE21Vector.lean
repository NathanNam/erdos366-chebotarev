import AE21Inflate
import X19ModRead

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

def Outer (f : Fin r → 𝓞 E) : Prop := ∀ i, f (x i) = 0

def axis (E : Type) [Field E] {m r : ℕ} (x : Fin m → Fin r)
    (i : Fin m) : Fin r → 𝓞 E := Pi.single (x i) 1

def difference (i : Fin m) := axis E x i - a i
def lifted (i : Fin m) := axis E x i + a i

theorem self_row (f : Fin r → 𝓞 E) (y : T) :
    row (dvd_refl n) f y = rowO E n f y := by
  change (∑ j, modO n (f j) * red E _ (y j)) = ∑ j, modO n (f j) * y j
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  obtain ⟨v,hv⟩ := modO_surjective (y j)
  rw [← hv,red_modO]

theorem axis_row (i : Fin m) (y : T) : rowO E n (axis E x i) y = y (x i) := by
  change (∑ j, modO n (axis E x i j) * y j) = _
  rw [Finset.sum_eq_single (x i)]
  · simp [axis]
  · intro j _ he
    simp [axis,Pi.single_eq_of_ne he]
  · simp

theorem minus_row (i : Fin m) (y : T) :
    rowO E n (difference x a i) y = y (x i) - rowO E n (a i) y := by
  rw [← axis_row x n i y]
  simp [difference,rowO,sub_mul,Finset.sum_sub_distrib]

theorem plus_row (i : Fin m) (y : T) :
    rowO E n (lifted x a i) y = y (x i) + rowO E n (a i) y := by
  rw [← axis_row x n i y]
  simp [lifted,rowO,add_mul,Finset.sum_add_distrib]

end
end Erdos366.Primary
