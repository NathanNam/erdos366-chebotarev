import SK171Meets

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G)
variable (Z : ScaledModel v.val a.κ₀) (M : ℕ) [NeZero M]
variable (F : JetRange (G := G) d p v M)

variable (b : Stage d) (U : ℝ) (sys : WindowPrice.System E)
  (q : ∀ g : ℕ, Plan d g)

/-- The normalized lower bound on the actual reduced prior bill with
the full numerical prefix credit. No overlap estimate is assumed. -/
theorem calibratedCredit (hp : p ∈ b.pr) (h : calibrated d b U sys q) :
    ∀ᶠ g : ℕ in atTop, ∀ l : ℕ, l ≤ g^40 →
    let a := q g
    let m := jetLoss d * (g:ℝ)^60
    let u := (g:ℝ)^60
    reducedCapacity d a id ∅ l m u -
      ((sys.W v.val a.κ₀).cost (beforePrefixes d a) -
        (sys.W v.val a.κ₀).cost ((XZ d a).background.scale (usedFraction g m u))) /
          normalizer (XZ d a) + rTotal d * ((l:ℝ) * Real.log p.val) -
            usedFraction g m u * (g:ℝ)^110 ≤ priorBill d b a sys p v l := by
  filter_upwards [h.2.1.2.2,eventually_gt_atTop 0,priorMeets d p v b.pr hp]
    with g hc hg hm
  exact fun l hl => billWithPrefix d p v (q g) b sys l hc hg (hm (q g) hc l hl)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.calibratedCredit
