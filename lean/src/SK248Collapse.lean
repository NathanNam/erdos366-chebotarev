import SK243End
import SK200Invariant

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


open Erdos366.Skeleton.ShortRows

omit [IsGalois ℚ E] in
/-- Sum over the labels before summing over places. Left multiplication
by the inverse local automorphism is a permutation separately at each
place. Only the total weight over each rational prime remains. -/
theorem collapse248 (D : Mesh) (i : S) {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ) :
    (∑ σ : Gal(E/ℚ), poleSum183 d D i σ s ρ) =
      ∑ m ∈ Finset.range D.N,
        (↑(∑ g : Gal(E/ℚ), d.scalar i g ((D.z m + D.z (m+1))/2)) : ℝ) *
        ∑ p ∈ cellPrimes183 D s ρ m, Real.log p.val := by
  simp_rw [fun σ => poleCells183 d D i σ s ρ hs hρ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [← one_mul ((_ : ℝ) * _), ← Global366.sum_weights E p, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum,← Finset.sum_mul,Nat.cast_sum]
  apply congrArg (fun a : ℝ => v.place.weight * (a * Real.log p.val))
  exact Fintype.sum_equiv (Equiv.mulLeft (frob v.val)⁻¹) _ _ (fun _ => rfl)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.collapse248
