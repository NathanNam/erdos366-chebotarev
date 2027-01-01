import SK226Signs
import SK147Portal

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


open Finset
open scoped BigOperators

/-- The quadratic coefficient carries the signs of the two selected
signal terms. All other products cancel by flipping a coordinate
that occurs exactly once. No assumption on the complex phases or
a separate sign for the quadratic coefficient is needed. -/
theorem mixed241 {ν I J : Type} [Fintype I] [Fintype J] [Fintype (ν → Bool)]
    (u : I → ν) (v : J → ν) (hu : Function.Injective u) (hv : Function.Injective v)
    (hd : ∀ i j, u i ≠ v j) (z : I → ℂ) (w : J → ℂ) (i : I) (j : J) (c : ℂ) :
    (𝔼 t : ν → Bool, (star (if t (u i) then -(if t (v j) then -c else c)
        else (if t (v j) then -c else c)) *
      (∑ l, if t (u l) then -z l else z l) *
      (∑ k, if t (v k) then -w k else w k)).re) =
      (star c * z i * w j).re := by
  have expand (a : ℂ) (f : I → ℂ) (g : J → ℂ) :
      (a * (∑ l, f l) * (∑ k, g k)).re =
        ∑ l, ∑ k, (a * f l * g k).re := by
    rw [Finset.mul_sum (a := a)]
    simp only [Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_comm
  simp_rw [expand, expect_sum_comm]
  rw [sum_eq_single i]
  · rw [sum_eq_single j]
    · rw [← Fintype.expect_const (ι := ν → Bool) (star c * z i * w j).re]
      refine expect_congr rfl fun t _ => ?_
      cases a : t (u i) <;> cases b : t (v j) <;> simp
    · intro k _ hkj
      rw [← neg_eq_self, ← expect_neg_distrib]
      let e : (ν → Bool) ≃ (ν → Bool) := Equiv.piCongrRight fun a =>
        if v k = a then ⟨not, not, Bool.not_not, Bool.not_not⟩ else Equiv.refl _
      apply Fintype.expect_equiv e
      intro t
      cases h : t (v k) <;> simp [e, h, hv.ne hkj, (hd i k).symm]
    · simp
  · intro l _ hli
    refine sum_eq_zero fun k _ => ?_
    rw [← neg_eq_self, ← expect_neg_distrib]
    let e : (ν → Bool) ≃ (ν → Bool) := Equiv.piCongrRight fun a =>
      if u l = a then ⟨not, not, Bool.not_not, Bool.not_not⟩ else Equiv.refl _
    apply Fintype.expect_equiv e
    intro t
    cases h : t (u l) <;> cases h' : t (v k) <;> simp [e, h, h', hu.ne hli, hd l j, hd l k]
  · simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mixed241
