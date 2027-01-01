import SK161Aggregate
import SK161Loss
import SK161DensityPair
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

variable (a : Plan d G) (sys : WindowPrice.System E)

/-- Open local window assertion at a single place in Spectral 13194–13225.
The right side is the actual reduced charge before the separate G^110
error. There is no summation over places, density law, or oldTotal here. -/
def oldLocalAt (l : ℕ) (p : Nat.Primes) (v : PPlace E p.val) : Prop :=
  let m := reciprocalCap d * Real.log p.val / p.val
  oldBudget d a (fun σ I J => oldPairAt a.κ₀ σ I J p v) ≤
    reducedCapacity d a (onX d) b.pr l m 0 -
      reducedMean (first d a) (sys.W v.val a.κ₀) b.pr l m 0

/-- All cutoffs retain their positions. The fixed primes and bad
discriminant places are excluded only in this local assertion. -/
def oldLocalTail (q : ∀ G : ℕ, Plan d G) : Prop :=
  ∀ᶠ G : ℕ in atTop, ∀ l : ℕ, 1 ≤ l → l ≤ G^40 →
    ∀ p ∈ large d (q G), p ∉ b.pr → ∀ v : PPlace E p.val, v.val.abv (discr E) = 1 →
      oldLocalAt d b (q G) sys l p v

def OldLocal : Prop := OnTail d b fun _ _ sys q => oldLocalTail d b sys q

theorem oldLocal_prime (l : ℕ) (p : Nat.Primes)
    (hu : ∀ v : FinPlace E, v.resPrime.val = p.val → v.e = 1)
    (hs : ∀ v : PPlace E p.val, oldLocalAt d b a sys l p v) :
    oldBudget d a (fun σ I J => oldPair a.κ₀ σ I J p) ≤ oldCredit d b a sys l p := by
  have he : (fun σ : Gal(E/ℚ) => fun I J => oldPair a.κ₀ σ I J p) =
      fun σ I J => ∑ v : PPlace E p.val, v.place.weight * oldPairAt a.κ₀ σ I J p v := by
    funext σ I J
    exact oldPair_average _ _ _ _ _ hu
  rw [he,oldBudget_sum d a univ (fun v σ I J => v.place.weight * oldPairAt a.κ₀ σ I J p v)]
  refine sum_le_sum fun v _ => ?_
  rw [oldBudget_smul d a v.place.weight (fun σ I J => oldPairAt a.κ₀ σ I J p v)]
  exact mul_le_mul_of_nonneg_left (hs v) v.place.weight_pos.le

/-- The first sum counts each rational prime exactly once. -/
theorem oldLocal_all (q : ∀ G : ℕ, Plan d G) (hg : geometry d q)
    (hl : oldLocalTail d b sys q) :
    ∀ᶠ G : ℕ in atTop, ∀ l : ℕ, 1 ≤ l → l ≤ G^40 →
      oldBudget d (q G) (fun σ I J => ∑ p ∈ large d (q G), oldPair (q G).κ₀ σ I J p) ≤
        ∑ p ∈ large d (q G), oldCredit d b (q G) sys l p := by
  filter_upwards [hl,old_unramified d q hg,disjointLarge d b.pr q hg] with G hG hu hd
  intro l h₁ h₂
  rw [oldBudget_sum d (q G) (large d (q G)) (fun p σ I J => oldPair (q G).κ₀ σ I J p)]
  refine sum_le_sum fun p hp => oldLocal_prime d b (q G) sys l p (hu p hp).1 fun v => ?_
  exact hG l h₁ h₂ p hp (fun he => disjoint_left.mp hd he hp) v ((hu p hp).2 v)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oldLocalAt
#print axioms Erdos366.Skeleton.Neutral.oldLocalTail
#print axioms Erdos366.Skeleton.Neutral.OldLocal
#print axioms Erdos366.Skeleton.Neutral.oldLocal_prime
#print axioms Erdos366.Skeleton.Neutral.oldLocal_all
