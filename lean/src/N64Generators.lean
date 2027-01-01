import N64Kernel
import N64AlgReduce

namespace Erdos366.Drop
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R] (C : Coeff u R X)
variable {r s t : Type} [Fintype r] [Fintype s] [Fintype t]
variable {p : Nat.Primes} {z : Tilt p} {n : ℕ}
variable (B : Coeff u (prism p).A X) {F : BProbe L I X}
variable {U W : Submodule (Trunc p z n) (r → (Trunc p z n))}

variable {B} {a : ℝ} (H : Model B F z n a)
variable (hu : U.FG) (hw : W.FG)

theorem cut_by_generators (M : Matrix r s (prism p).A)
    (hm : Submodule.span (Trunc p z n) (Set.range (fun j => red p z n r (M.col j))) = U)
    (Q : BProbe L I (V r X)) :
    Q ≤ cutBy H hu ↔ Q ≤ copies r F ∧ ∀ j, Q.pull (column B (M.col j)) = ⊥ := by
  rw [cut_test]
  refine and_congr_right fun hq => ?_
  rw [← red_range] at hm
  rw [← hm,lift_range_le M _ (floor_kills H hq)]
  simp_rw [← killed_iff]
  have hg : LinearMap.range M.mulVecLin ≤ killed B Q ↔ ∀ w, M.mulVec w ∈ killed B Q :=
    by
      constructor
      · exact fun h w => h ⟨w,rfl⟩
      · rintro h y ⟨w,rfl⟩
        exact h w
  rw [← hg,Matrix.range_mulVecLin,Submodule.span_le]
  exact Set.range_subset_iff

theorem cut_from_any (M : Matrix r s (prism p).A)
    (hm : LinearMap.range (redMatrix p z n M) = U) :
    ∀ Q, Q ≤ cutBy H hu ↔ Q ≤ copies r F ∧ ∀ j, Q.pull (column B (M.col j)) = ⊥ :=
  cut_by_generators H hu M ((red_range _).symm.trans hm)

end
end Erdos366.Drop
