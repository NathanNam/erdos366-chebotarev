import SK848End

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


open Finset Matrix Erdos366.Chain Erdos366.Noise
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000
variable {C : Type} [Fintype C] [DecidableEq C] {F : C → Type}
    [∀ i, Fintype (F i)]
variable [∀ i, DecidableEq (F i)] {I : Type} (b : ∀ i, Link I (F i))
variable (hi : Function.Injective (fun j : Σ i, F i => (b j.1).l j.2))

theorem taxes849 (p q : (Σ i, F i) → ℝ) :
    tax807 p q (join848 b hi) =
      ∑ i, tax807 (fun j => p ⟨i,j⟩) (fun j => q ⟨i,j⟩) (b i) := by
  simp only [tax807,Fintype.sum_sigma,sum_sub_distrib,join848,blockDiagonal'_apply_eq]

theorem sample849 (x : (Σ i, F i) → ℂ) :
    (star x ⬝ᵥ (join848 b hi).G *ᵥ x).re - (x ⬝ᵥ (join848 b hi).K *ᵥ x).re =
    ∑ i, ((star (fun j => x ⟨i,j⟩) ⬝ᵥ (b i).G *ᵥ (fun j => x ⟨i,j⟩)).re -
      ((fun j => x ⟨i,j⟩) ⬝ᵥ (b i).K *ᵥ (fun j => x ⟨i,j⟩)).re) := by
  simp only [join848,quadratic846,Complex.re_sum,sum_sub_distrib]
  rfl

theorem charge849 {X : Type} [Fintype X] (x : X → (Σ i, F i) → ℂ) :
    charge746 (join848 b hi) x =
      ∑ i, charge746 (b i) (fun a j => x a ⟨i,j⟩) := by
  have ht : (join848 b hi).G.trace.re = ∑ i, (b i).G.trace.re := by
    simp only [join848,trace_blockDiagonal',Complex.re_sum]
  simp only [charge746,sample849 b hi,ht,rmean,← sum_div,sum_add_distrib,← mul_sum]
  rw [sum_comm]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.taxes849
#print axioms Erdos366.Skeleton.Neutral.sample849
#print axioms Erdos366.Skeleton.Neutral.charge849
