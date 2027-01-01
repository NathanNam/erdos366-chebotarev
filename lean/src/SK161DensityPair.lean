import SK161DensityWeight
import SK161Pulse
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

open Erdos366.Skeleton.Prime (coefficient)

/-- A place sees only its own Frobenius label. This is the integral
in the reciprocal nominal current coordinate, before leaf scaling. -/
def oldPairAt (κ : ℝ) (σ : Gal(E/ℚ)) (I J : Band) (p : Nat.Primes)
    (v : PPlace E p.val) : ℝ :=
  if frob v.val = σ then
    ∫ u in Set.Icc (1/I.hi) (1/I.lo),
      {w : ℝ | (p.val:ℝ) ∈ Set.Icc (J.lo*w/κ) (J.hi*w/κ)}.indicator
        (fun _ => Real.log p.val / (p.val:ℝ)) u
  else 0

omit [IsGalois ℚ E] in
/-- Regroup the weighted places without changing the Frobenius
element to a conjugacy class or adding a second degree factor. -/
theorem oldPair_average (κ : ℝ) (σ : Gal(E/ℚ)) (I J : Band) (p : Nat.Primes)
    (hu : ∀ v : FinPlace E, v.resPrime.val = p.val → v.e = 1) :
    oldPair κ σ I J p = ∑ v : PPlace E p.val, v.place.weight * oldPairAt κ σ I J p v := by
  let f := {w : ℝ | (p.val:ℝ) ∈ Set.Icc (J.lo*w/κ) (J.hi*w/κ)}.indicator
    (fun _ => Real.log p.val / (p.val:ℝ))
  have hp : oldPulse κ σ J p = fun u => coefficient {σ} p.val * f u := by
    funext u
    simp only [oldPulse,f,Set.indicator_apply,mul_ite,mul_zero]
  rw [oldPair,hp,integral_const_mul,old_coefficient_weight σ p hu,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_assoc,ite_mul,one_mul,zero_mul]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oldPairAt
#print axioms Erdos366.Skeleton.Neutral.oldPair_average
