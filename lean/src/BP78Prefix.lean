import BP78Move

namespace Erdos366.CollisionGate
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {F : Type} [Field F] {b r : ℕ}

def first (hr : r ≤ b) (x : Fin b → F) : Fin r → F := fun i => x (i.castLE hr)

theorem first_sub (hr : r ≤ b) (x y : Fin b → F) :
    first hr (x - y) = first hr x - first hr y := rfl

def split (F : Type) [Field F] (hr : r ≤ b) :
    (Fin b → F) ≃ ((Fin r → F) × (Fin (b-r) → F)) :=
  let e := (finSumFinEquiv (m := r) (n := b-r)).trans (finCongr (Nat.add_sub_of_le hr))
  (Equiv.arrowCongr e.symm (Equiv.refl F)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem split_first (hr : r ≤ b) (x : Fin b → F) : (split F hr x).1 = first hr x := by
  funext i
  change x _ = x _
  congr 1

def zeroTest (hr : r ≤ b) (x : Fin b → F) : ℝ := if first hr x = 0 then 1 else 0

theorem at_zero (hr : r ≤ b) : zeroTest (F := F) hr 0 = 1 :=
  ite_eq_left (by rfl)

theorem kernel_sum [Fintype F] (hr : r ≤ b) :
    (∑ x : Fin b → F, zeroTest hr x) = (Fintype.card F:ℝ)^(b-r) := by
  let w : (Fin r → F) × (Fin (b-r) → F) → ℝ := fun z => if z.1 = 0 then 1 else 0
  have e : zeroTest hr = w ∘ split F hr := by
    funext x
    simp only [Function.comp_apply,zeroTest,w,split_first]
  rw [e,show (∑ x, (w ∘ split F hr) x) = ∑ z, w z from Equiv.sum_comp _ w,
    Fintype.sum_prod_type,sum_comm]
  simp [w]

end
end Erdos366.CollisionGate
