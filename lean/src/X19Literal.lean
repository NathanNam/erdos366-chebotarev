import X19Matrix

namespace Erdos366.Diagonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage
open Erdos366.FrameCost

variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes} {m n : ℕ}
variable {R : Type} [CommRing R]

/-- Project a tuple of coefficients onto the chosen integral basis. -/
def unpack (v : Fin m → Over E R) (i : Fin m × Over.Ix E) : R :=
  Over.proj i.2 (v i.1)

/-- Integer matrix for the action on the basis vectors in each column. -/
def blocks (D : Matrix (Fin n) (Fin m) (𝓞 E)) :
    Matrix (Fin n × Over.Ix E) (Fin m × Over.Ix E) ℤ :=
  Matrix.of fun i j => (Over.basis E).equivFun (D i.1 j.1 * Over.basis E j.2) i.2

theorem blocks_apply (D : Matrix (Fin n) (Fin m) (𝓞 E)) (v : Fin m → Over E R) :
    ((blocks D).map (Int.cast : ℤ → R)).mulVec (unpack v) =
      unpack ((D.map Over.r).mulVec v) := by
  funext ⟨i,k⟩
  change (∑ j, ((blocks D (i,k) j : ℤ) : R) * unpack v j) =
    Over.proj k (∑ j, Over.r (D i j) * v j)
  rw [Fintype.sum_prod_type,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Over.proj_mul_left]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← map_mul,Over.proj_r,mul_comm]
  rfl

theorem flatten_literal (D : Matrix (Fin n) (Fin m) (𝓞 E))
    (f : Col ((prism p).R E) m →ₗ[(prism p).R E] Col ((prism p).R E) n)
    (hf : ∀ v, f v = (D.map ((prism p).const E)).mulVec v) :
    flatten (integral p E m) (integral p E n) f =
      (blocks D).map (Int.cast : ℤ → (prism p).A) := by
  apply Matrix.ext_of_mulVec_single
  intro k
  generalize (Pi.single k 1 : Fin m × Over.Ix E → (prism p).A) = w
  obtain ⟨v,rfl⟩ := (integral p E m).surjective w
  rw [flatten_apply,hf]
  exact (blocks_apply D (R := (prism p).A) v).symm

end
end Erdos366.Diagonal
