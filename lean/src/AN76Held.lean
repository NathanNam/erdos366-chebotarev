import AN76Conditional

namespace Erdos366.Carry
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor

variable {ι X : Type} {r : ℕ} (x : X → ι → ℤ)

def old (r : ℕ) (w : X × Fresh ι r) := x w.1
def witness (w : X × Fresh ι r) := w.2.1

theorem determined (a b : X × Fresh ι r) (he : old x r a = old x r b)
    (hw : witness a = witness b) : vector r x a = vector r x b := by
  change x a.1 = x b.1 at he
  change a.2.1 = b.2.1 at hw
  unfold vector
  rw [he,hw]

variable {I J : Sector} {A : Env (X × Fresh ι r)}

theorem typed (h : J ≤ I) (h₁ : A.Typed I (old x r)) (h₂ : A.Typed J witness) :
    A.Typed I (vector r x) := by
  intro a b hab
  exact determined x a b (h₁ hab) ((h₂.mono h) hab)

/-- The two floor readings suffice. No separate floor hypothesis for the carry. -/
theorem held [Finite X] [Finite ι] {L : PriceModel} {b : Body L (X × Fresh ι r)} (a : Plane)
    (h₁ : b + Body.tap L a (old x r) ≤ b) (h₂ : b + Body.tap L a witness ≤ b) :
    b + Body.taps L {a} (vector r x) ≤ b := by
  have hl : Body.tap L a (vector r x) ≤ Body.tap L a (fun w => (old x r w, witness w)) :=
    Body.tap_mono L a (fun u v he => determined x u v (congrArg Prod.fst he) (congrArg Prod.snd he))
  rw [Body.tap_pair] at hl
  rw [Body.taps_singleton]
  refine (add_le_add (le_refl b) hl).trans ?_
  rw [← add_assoc]
  exact (add_le_add h₁ le_rfl).trans h₂

theorem width (I : Sector) {H : ℝ} (hH : 0 ≤ H) :
    I.w ({0} ∪ {up H}) - I.w {0} = I.mass * H := by
  rw [Finset.singleton_union,Sector.w_pair]
  simp [max_eq_right hH]

end
end Erdos366.Carry
