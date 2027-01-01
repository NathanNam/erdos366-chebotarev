import SK1101End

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


open Gauss OAI.NumberTheory.ExtendedRiemannHypothesis
set_option maxHeartbeats 1050000
set_option maxRecDepth 42000
variable {K B X ν D : Type} [Field K] [Field B] [Fintype D]
    (A : Env X) (V : View Plane X) (hv : V.Separates)
    (N : D → ℕ) (v : ∀ i, Fin (N i+1) → ν)
    (a : ∀ i, Fin (N i+1) → X → K) (ha : ∀ i k x, IsIntegral ℤ (a i k x))
    {n : ℕ} (m : D → Fin (n+1) → ν) (H : ℝ)

def marker1102 (z : ν → K) (i : D) (k : Fin (n+1)) :=
  if k.val = 0 then 1 else z (m i k)

def actual1102 (hv : V.Separates) (ha : ∀ i k x, IsIntegral ℤ (a i k x)) : Trial K ν X where
  env := A
  tap := V
  S := D
  idx _ := Fin (n+1)
  site _ := up H
  coeff i k x := (if k.val = 0 then 1 else MvPolynomial.X (m i k)) *
    chain1101 (v i) (a i) x ^ k.val
  sep _ _ h := hv h
  unit i := ⟨0,fun x => by simp⟩
  integral i k x := by
    refine mul_mem ?_ (pow_mem (integral1101 _ _ (ha i) x) _)
    split
    · exact one_mem _
    exact intPoly_X _

include hv ha in
theorem read1102 (σ : K →+* B) (z : ν → B) (i : D) (k : Fin (n+1)) (x : X) :
    MvPolynomial.eval₂Hom σ z ((actual1102 A V N v a m H hv ha).coeff i k x) =
      marker1102 m z i k * input1095 (z ∘ v i) (fun j u => σ (a i j u)) x ^ k.val := by
  change MvPolynomial.eval₂Hom σ z
    ((if k.val = 0 then 1 else MvPolynomial.X (m i k)) *
    chain1101 (v i) (a i) x ^ k.val) = _
  rw [map_mul,map_pow,eval1101]
  unfold marker1102
  split <;> simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.marker1102
#print axioms Erdos366.Skeleton.Neutral.actual1102
#print axioms Erdos366.Skeleton.Neutral.read1102
