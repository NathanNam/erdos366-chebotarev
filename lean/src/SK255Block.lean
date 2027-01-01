import SK252End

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


open PowerPrice
variable {F X A : Type} [Field F] [Field A] {ι : Fin 2 → Type}
local notation "ν₀" => Var X ι

/-- Cold integrality of the evaluated quadratic block. The signal
coordinates and the auxiliary variable need not be integral separately. -/
theorem block255 (a : ι 0) (b : ι 1) (c : F) (τ : F →+* A) (z : Option ν₀ → A)
    (v : AbsoluteValue A ℝ) (hv : IsNonarchimedean v) (hc : v (τ c) ≤ 1)
    (hp : v (z (some (.inl ⟨0,a⟩))) * v (z (some (.inl ⟨1,b⟩))) ≤ 1)
    (hz : v (z none) * (v (z (some (.inl ⟨0,a⟩))) * v (z (some (.inl ⟨1,b⟩)))) ≤ 1)
    (i j : Fin 2) :
    v (((1-z none) • (pairPoly252 (X:=X) a b c).map
      (MvPolynomial.eval₂Hom τ (z ∘ some))) i j) ≤ 1 := by
  have hm : v (1-z none) ≤ max 1 (v (z none)) := by
    rw [sub_eq_add_neg]
    exact (hv _ _).trans_eq (by rw [map_one,v.map_neg])
  let t := v (z (some (.inl ⟨0,a⟩))) * v (z (some (.inl ⟨1,b⟩)))
  have ht : 0 ≤ t := mul_nonneg (v.nonneg _) (v.nonneg _)
  have he : v (1-z none) * (v (τ c) * t) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht hc) (v.nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_right hm ht).trans ?_
    rw [max_mul_of_nonneg _ _ ht,one_mul]
    exact max_le hp hz
  fin_cases i <;> fin_cases j <;> simp [pairPoly252, mul_assoc] <;> exact he

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.block255
