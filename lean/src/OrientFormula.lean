import OrientVariance

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
  {M N : ℕ}

variable (T : Slots K M)

/-- Compute an ordered pair using only label shifts, averaging and the
normalized discriminant. The low slot is passed first here. -/
def crossForm (p : Nat.Primes) (i j : Fin N) (x y : Aut K → ℝ) :=
  if hp : p.val = M then
    1 / (p.val:ℝ)^j.val * (∑ g, x g) * (∑ h, y h) / (Fintype.card (Aut K) : ℝ)
  else
    1 / (p.val:ℝ)^j.val * ∑ g, y ((T.lift hp (j.val-i.val)).choose * g) * x g

def localForm (p : Nat.Primes) (i j : Fin N) (x y : Aut K → ℝ) :=
  if i < j then crossForm T p i j x y
  else if j < i then crossForm T p j i y x
  else diagForm M p i x y

variable (v : PPlace K p.val)

theorem rect_cross {i j : Fin N} (hij : i < j) (x y : Aut K → ℝ)
    (hs : Sided T x ∨ Sided T y) :
    rect v i j x y = crossForm T p i j x y := by
  unfold crossForm
  split
  · next hp =>
    subst M
    rcases hs with hx|hy
    · rw [special_rect T v hij hx y]
      ring
    · rw [special_rect_reverse T v hij x hy]
      ring
  · next hp => exact rect_pair T v hp hij (T.lift hp _).choose_spec x y hs

theorem rect_formula (i j : Fin N) (x y : Aut K → ℝ)
    (hs : Sided T x ∨ Sided T y) :
    rect v i j x y = localForm T p i j x y := by
  unfold localForm
  split
  · next h => exact rect_cross T v h _ _ hs
  next h =>
    split
    · next h' => rw [rect_sym]; exact rect_cross T v h' _ _ hs.symm
    next h' =>
      obtain rfl := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
      exact rect_diag T v i _ _ hs

theorem rect_expand (i j : Fin N) (x y z w : Aut K → ℝ) (hx : Sided T x)
    (hy : Sided T y) :
    rect v i j (x+z) (y+w) - rect v i j x y - rect v i j z w =
      localForm T p i j x w + localForm T p i j z y := by
  rw [← rect_formula T v i j x w (.inl hx),← rect_formula T v i j z y (.inr hy)]
  simp only [rect,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [Pi.add_apply]
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms rect_cross
#print axioms rect_formula
#print axioms rect_expand
