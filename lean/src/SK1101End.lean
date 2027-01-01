import SK1100End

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


open Gauss Finset
set_option maxHeartbeats 900000
variable {K B X ν : Type} [Field K] [Field B] {N : ℕ}
    (v : Fin (N+1) → ν) (a : Fin (N+1) → X → K)

def chain1101 (x : X) : MvPolynomial ν K :=
  ∑ k : Fin (N+1), (∏ i ∈ Iic k, MvPolynomial.X (v i)) * MvPolynomial.C (a k x)

theorem integral1101 (h : ∀ k x, IsIntegral ℤ (a k x)) (x : X) :
    chain1101 v a x ∈ intPoly ν K := by
  refine sum_mem fun k _ => mul_mem (prod_mem fun i _ => intPoly_X _) ?_
  exact intPoly_C (h k x)

theorem eval1101 (σ : K →+* B) (z : ν → B) (x : X) :
    MvPolynomial.eval₂Hom σ z (chain1101 v a x) =
      input1095 (z ∘ v) (fun k y => σ (a k y)) x := by
  simp only [chain1101,input1095,map_sum,map_mul,map_prod,Function.comp_apply,
    MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.chain1101
#print axioms Erdos366.Skeleton.Neutral.integral1101
#print axioms Erdos366.Skeleton.Neutral.eval1101
