import SK228End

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


/-- Subtract a chosen lift from each input. The resulting kernel
coordinate completes the quotient reading to a bijection of finite sets. -/
theorem fibers266 {Q B : Type} [AddCommGroup Q] [AddCommGroup B] [Finite Q] [Finite B]
    (f : Q →+ B) (hf : Function.Surjective f) :
    ∃ h : Q → ↥f.ker, (∀ x y, f x = f y → h x = h y → x = y) ∧
      Real.log (Nat.card (↥f.ker)) = Real.log (Nat.card Q) - Real.log (Nat.card B) := by
  choose s hs using hf
  let h : Q → ↥f.ker := fun x => ⟨x - s (f x), by
    rw [AddMonoidHom.mem_ker,map_sub,hs,sub_self]⟩
  let e : Q ≃ ↥f.ker × B := {
    toFun := fun x => (h x, f x)
    invFun := fun p => p.1.val + s p.2
    left_inv := fun x => sub_add_cancel x (s (f x))
    right_inv := by
      rintro ⟨k,b⟩
      have he : f (k.val + s b) = b := by
        rw [map_add, AddMonoidHom.mem_ker.mp k.property, hs, zero_add]
      exact Prod.ext (Subtype.ext (by
        change k.val + s b - s (f (k.val + s b)) = k.val
        rw [he, add_sub_cancel_right])) he }
  refine ⟨h,fun _ _ hf' hh => e.injective (Prod.ext hh hf'),?_⟩
  rw [Nat.card_congr e,Nat.card_prod,Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    add_sub_cancel_right]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fibers266
