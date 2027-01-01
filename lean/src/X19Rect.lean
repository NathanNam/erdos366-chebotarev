import X19Tensor

namespace Erdos366.Diagonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage
open Erdos366.FrameCost Erdos366.Drop Filter Erdos366.Action Erdos366.Columns
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
attribute [local instance] Erdos366.Columns.library_profiles

variable {E : Type} [Field E] [NumberField E] {m n : ℕ} {R : Type} [CommRing R]

def tensorBlocks (M : Matrix (Fin n) (Fin m) (Over E R)) :
    Matrix (Fin n × Over.Ix E) (Fin m × Over.Ix E) R :=
  Matrix.of fun i j => Over.proj i.2 (M i.1 j.1 * Over.r (Over.basis E j.2))

theorem tensorBlocks_apply (M : Matrix (Fin n) (Fin m) (Over E R)) (v : Fin m → Over E R) :
    (tensorBlocks M).mulVec (unpack v) = unpack (M.mulVec v) := by
  funext ⟨i,k⟩
  change (∑ j, tensorBlocks M (i,k) j * unpack v j) =
    Over.proj k (∑ j, M i j * v j)
  rw [Fintype.sum_prod_type,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Over.proj_mul_left]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem flatten_tensor {p : Nat.Primes} (M : Matrix (Fin n) (Fin m) ((prism p).R E))
    (f : Col ((prism p).R E) m →ₗ[(prism p).R E] Col ((prism p).R E) n)
    (hf : ∀ v, f v = M.mulVec v) :
    flatten (integral p E m) (integral p E n) f =
      tensorBlocks (M.map (wrap E (prism p).A)) := by
  apply Matrix.ext_of_mulVec_single
  intro k
  generalize (Pi.single k 1 : Fin m × Over.Ix E → (prism p).A) = w
  obtain ⟨v,rfl⟩ := (integral p E m).surjective w
  rw [flatten_apply,hf]
  exact (tensorBlocks_apply (M.map (wrap E (prism p).A))
    (fun j => wrap E (prism p).A (v j))).symm

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (l d : ℕ)

/-- The two matrix actions commute with the coordinate conversion,
on every vector at all indices in one common large set. -/
theorem rectangular_action (M : Matrix (Fin n) (Fin m) ((prism v.resPrime).R E))
    (f : Col ((prism v.resPrime).R E) m →ₗ[(prism v.resPrime).R E]
      Col ((prism v.resPrime).R E) n)
    (hf : ∀ w, f w = M.mulVec w) :
    ∀ᶠ i in Z.U, ∀ w : Fin m → Over E (T Z l i),
      actM (chooseRep (ordinary Z l d))
        (flatten (integral v.resPrime E m) (integral v.resPrime E n) f) i (unpack w) =
        unpack ((M.map (fun c => (action Z E l d).rep c i)).mulVec w) := by
  rw [flatten_tensor M f hf]
  filter_upwards [eventually_all.mpr (fun j : Fin n × Over.Ix E => eventually_all.mpr
    (fun k : Fin m × Over.Ix E => tensor_rep Z l d (M j.1 k.1) j.2 k.2))] with i hi w
  rw [← tensorBlocks_apply]
  funext j
  exact Finset.sum_congr rfl fun k _ => congrArg (· * unpack w k) (hi j k)

end
end Erdos366.Diagonal
