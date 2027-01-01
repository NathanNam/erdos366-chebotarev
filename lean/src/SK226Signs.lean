import SK210Trial

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ

open NumberField Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators

open PowerPrice Finset
open scoped RealInnerProductSpace

/-- Coordinate flips cancel each mixed term. This argument follows the private
sign energy calculation in PowerPrice/Torus.lean. -/
theorem diagonal226 {ν I : Type} [Fintype I] [Fintype (ν → Bool)]
    (u : I → ν) (hu : Function.Injective u) (z : I → ℂ) :
    (𝔼 d : ν → Bool, ‖∑ l, if d (u l) then -z l else z l‖ ^ 2) =
      ∑ l, ‖z l‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [← Fintype.expect_const (ι := ν → Bool) ⟪z i, z i⟫]
    refine expect_congr rfl fun d _ => ?_
    split
    · rw [inner_neg_left, inner_neg_right, neg_neg]
    · rfl
  · intro j _ h
    rw [← neg_eq_self, ← expect_neg_distrib]
    let e : (ν → Bool) ≃ (ν → Bool) := Equiv.piCongrRight fun a =>
      if u i = a then ⟨not, not, Bool.not_not, Bool.not_not⟩ else Equiv.refl _
    apply Fintype.expect_equiv e
    intro d
    rw [← inner_neg_left]
    congr 1
    · cases hd : d (u i) <;> simp [e, hd]
    · simp [e, hu.ne h.symm]
  · simp

/-- Under independent sign changes, the signal energy at arbitrary
unit radii is exactly the sum of squares of the embedded coefficients.
The signs also run over all the penalty coordinates. -/
theorem signs226 {A X S : Type} {ι : S → Type}
    [Field A] [∀ i, Fintype (ι i)] [Fintype (Var X ι → Bool)]
    (R : Rig A X ι) (τ : A →+* ℂ) (z : Var X ι → ℂ)
    (hz : ∀ i j, ‖sig z i j‖ = 1) (i : S) (x : X) :
    (𝔼 d : Var X ι → Bool,
      ‖R.signal τ (sig (fun j => if d j then -z j else z j)) i x‖ ^ 2) =
      ∑ l, ‖τ (R.coeff i l x)‖ ^ 2 := by
  simp only [Rig.signal, sig, ite_mul, neg_mul]
  rw [diagonal226]
  · refine sum_congr rfl fun j _ => ?_
    rw [norm_mul, show ‖z (.inl ⟨i, j⟩)‖ = 1 from hz i j, one_mul]
  · intro j k h
    simpa using h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.diagonal226
#print axioms Erdos366.Skeleton.Neutral.signs226
