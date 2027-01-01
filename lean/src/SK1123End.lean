import SK1118End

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


open scoped BigOperators
open Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 40000
variable {Λ A B : Type} [Fintype Λ] [Finite A] [Finite B]
    {D : Λ → Type} [∀ a, Fintype (D a)]

theorem squares1123 (e : A ≃ B × (∀ a, D a)) (f : A → ℂ)
    (g : B → ℂ) (h : ∀ a, D a → ℂ)
    (hf : ∀ i, f i = g (e i).1 * ∏ a, h a ((e i).2 a)) :
    (∑ᶠ i, ‖f i‖^2) = (∑ᶠ j, ‖g j‖^2) * ∏ a, ∑ k, ‖h a k‖^2 := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,
    Fintype.prod_sum (fun a k => ‖h a k‖^2),Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (fun j (k : ∀ a, D a) => ‖g j‖^2 * ∏ a, ‖h a (k a)‖^2)]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [hf,norm_mul,norm_prod,mul_pow,Finset.prod_pow]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.squares1123
