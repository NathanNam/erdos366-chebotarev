import BO78Root

namespace Erdos366.RingGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
open Polynomial
variable {O R : Type} [CommRing O] [CommRing R]

/-- Evaluate a coefficient vector in the global batch ring. -/
def vector (b : ℕ) (δ : O) (x : Fin b → O) : Extension b δ :=
  ∑ j, base b δ (x j) * root b δ ^ j.val

theorem mapped_relation (b : ℕ) (δ : O) (σ : O →+* R) :
    (equation b δ).eval₂ ((base b (σ δ)).comp σ) (root b (σ δ)) = 0 := by
  change (X ^ b - C δ).eval₂ ((base b (σ δ)).comp σ) (root b (σ δ)) = 0
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,root_power,RingHom.comp_apply,sub_self]

def extend (b : ℕ) (δ : O) (σ : O →+* R) : Extension b δ →+* Extension b (σ δ) :=
  AdjoinRoot.lift ((base b (σ δ)).comp σ) (root b (σ δ)) (mapped_relation b δ σ)

theorem extend_root (b : ℕ) (δ : O) (σ : O →+* R) :
    extend b δ σ (root b δ) = root b (σ δ) :=
  AdjoinRoot.lift_root (mapped_relation b δ σ)

theorem extend_base (b : ℕ) (δ : O) (σ : O →+* R) (x : O) :
    extend b δ σ (base b δ x) = base b (σ δ) (σ x) :=
  AdjoinRoot.lift_of (mapped_relation b δ σ)

theorem extend_vector (b : ℕ) (δ : O) (σ : O →+* R) (x : Fin b → O) :
    extend b δ σ (vector b δ x) = vector b (σ δ) (σ ∘ x) := by
  simp only [vector,map_sum,map_mul,map_pow,extend_root,extend_base,Function.comp_apply]

end
end Erdos366.RingGate
