import CX11Built

namespace Erdos366.SingleRuns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8500
open NumberField
open Erdos366.RingGate Erdos366.CascadeGate Erdos366.ShadowProduct
open Erdos366.ShadowField Erdos366.PacketFamily Erdos366.LeafScale Erdos366.MarkerFee

variable {O K V : Type} [CommRing O] [IsDomain O] {b : ℕ}

/-- Polynomial coordinates are linear over the entire coefficient ring. -/
def vectorMap (b : ℕ) (δ : O) : (Fin b → O) →ₗ[O] Extension b δ where
  toFun := vector b δ
  map_add' x y := by
    simp only [vector, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    change vector b δ (a • x) = a • vector b δ x
    rw [Algebra.smul_def a (vector b δ x)]
    change _ = base b δ a * vector b δ x
    simp only [vector, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

/-- A module identification. Multiplication on the right uses T^b = δ. -/
def coefficientEquiv (hb : 0 < b) (δ : O) : (Fin b → O) ≃ₗ[O] Extension b δ :=
  LinearEquiv.ofBijective (vectorMap b δ) (bijective hb δ)

/-- Allow tests mixing all packets. -/
def familyEquiv (K : Type) (hb : 0 < b) (δ : O) :
    (K → Fin b → O) ≃ₗ[O] (K → Extension b δ) :=
  LinearEquiv.piCongrRight (fun _ => coefficientEquiv hb δ)

variable [AddCommGroup V] [Module O V]

theorem test_from_coordinates (hb : 0 < b) (δ : O) (g : (K → Fin b → O) →ₗ[O] V) :
    ∃ φ : (K → Extension b δ) →ₗ[O] V,
      ∀ x, φ (familyEquiv K hb δ x) = g x := by
  refine ⟨g.comp (familyEquiv K hb δ).symm.toLinearMap, ?_⟩
  intro x
  simp

theorem test_to_coordinates (hb : 0 < b) (δ : O) (φ : (K → Extension b δ) →ₗ[O] V) :
    ∃ g : (K → Fin b → O) →ₗ[O] V,
      ∀ x, φ (familyEquiv K hb δ x) = g x :=
  ⟨φ.comp (familyEquiv K hb δ).toLinearMap, fun _ => rfl⟩

/-- The additive integer table for the actual outputs factors through the
linear family map after regrouping each coefficient in the integral basis. -/
theorem output_coordinates {E Y : Type} [Field E] [NumberField E] {G : ℕ}
    (δ : 𝓞 E) (z : K → Y → Vec (Coord E G)) (y : Y) :
    outputs (table (batch_positive G) δ (frame E)) z y =
      familyEquiv K (batch_positive G) δ
        (fun a i => frame E (fun j => z a y (i, j))) := by
  rfl

end
end Erdos366.SingleRuns
