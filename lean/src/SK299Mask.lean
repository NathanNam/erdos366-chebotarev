import SK297End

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
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators
variable {F B ν X : Type} [Field F] [Field B]
  (Y : Gauss.Trial F ν X) (j₀ : ∀ s, Y.idx s) (hj : ∀ s x, Y.coeff s (j₀ s) x = 1)
  (U : Finset ν) (m : ℕ)

open Erdos366.Prices.Cut
open OAI.NumberTheory.Transcendence.Tensor
set_option maxHeartbeats 8500000

def count299 (k : Y.gears.idx) : ℕ :=
  ∑ s : Y.S, if k s = j₀ s then 0 else 1

theorem countZero299 (k : Y.gears.idx) (hk : count299 Y j₀ k = 0) :
    ∀ s, k s = j₀ s := by
  intro s
  have h := (sum_eq_zero_iff_of_nonneg (s:=univ) (f:=fun s => if k s = j₀ s then 0 else 1)
     (fun _ _ => Nat.zero_le _)).mp hk s (mem_univ s)
  split at h
  · assumption
  · contradiction

theorem power299 (k : Y.gears.idx) :
    (∏ s : Y.S, mult297 Y j₀ U m s (k s)) =
      (mask297 U (m*count299 Y j₀ k) : MvPolynomial ν F) := by
  rw [mask297,pow_mul,count299,← Finset.prod_pow_eq_pow_sum]
  refine prod_congr rfl fun s _ => ?_
  rw [mult297]
  split <;> simp [*,mask297]

theorem gears299 (x : X) (k : Y.gears.idx) :
    (shield297 Y j₀ hj U m).gears.coeff x k =
      mask297 U (m*count299 Y j₀ k) * Y.gears.coeff x k := by
  change (∏ s : Y.S, mult297 Y j₀ U m s (k s) * Y.coeff s (k s) x) = _
  rw [prod_mul_distrib,power299]

def reserve299 (Q : X → Y.gears.idx → MvPolynomial (Option ν) F)
    (x : X) (k : Y.gears.idx) :=
  MvPolynomial.rename some ((shield297 Y j₀ hj U m).gears.coeff x k) +
    (1-MvPolynomial.X (none : Option ν)) * Q x k

theorem anchor299 (Q : X → Y.gears.idx → MvPolynomial (Option ν) F) (x : X) :
    atOne (reserve299 Y j₀ hj U m Q x) = (shield297 Y j₀ hj U m).gears.coeff x := by
  funext k
  unfold atOne reserve299
  rw [map_add,Polynomial.eval_add,padSpecialize226]
  simp


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.count299
#print axioms Erdos366.Skeleton.Neutral.countZero299
#print axioms Erdos366.Skeleton.Neutral.power299
#print axioms Erdos366.Skeleton.Neutral.gears299
#print axioms Erdos366.Skeleton.Neutral.reserve299
#print axioms Erdos366.Skeleton.Neutral.anchor299
