import R59Data

namespace Erdos366.Rear
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I D K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {Z : I → Type} {B : I → Finset Plane}

/-- The first two legs of each variable copy the common assignment.
All its remaining legs are the extra records at its own set of sites. -/
abbrev Legs (B : Finset Plane) := Option (Option ↥B)

def legSite (a b : Plane) (B : Finset Plane) : Legs B → Plane
  | none => a
  | some none => b
  | some (some j) => j.val

theorem leg_image (a b : Plane) (B : Finset Plane) :
    Finset.univ.image (legSite a b B) = {a,b} ∪ B := by
  ext x
  simp only [Finset.mem_image, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_ | (_ | j), rfl⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr j.property
  · rintro ((rfl | rfl) | hx)
    · exact ⟨none, rfl⟩
    · exact ⟨some none, rfl⟩
    · exact ⟨some (some ⟨x,hx⟩), rfl⟩

def separate (g : D ≃ (∀ i, Z i)) (B : I → Finset Plane) :
    Space D Z B ≃ (∀ i, Legs (B i) → Z i) where
  toFun x i
    | none => g x.1.1 i
    | some none => g x.1.2 i
    | some (some j) => x.2 i j
  invFun y := ((g.symm fun i => y i none, g.symm fun i => y i (some none)),
    fun i j => y i (some (some j)))
  left_inv x := by simp
  right_inv y := by
    funext i j
    rcases j with (_ | (_ | j)) <;> simp

theorem local_separate (g : D ≃ (∀ i, Z i)) (B : I → Finset Plane) (a b : Plane) :
    (layout a b D Z B).Local
      (Layout.pi fun i => Layout.shared (legSite a b (B i)) (Z i)) (separate g B) := by
  intro s x y he i
  rintro (_ | (_ | j)) hs
  · exact congrArg (fun d => g d i) (he.1.1 hs)
  · exact congrArg (fun d => g d i) (he.1.2 hs)
  · exact he.2 i j hs

end
end Erdos366.Rear
