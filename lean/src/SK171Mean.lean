import SK171End
import SK171Error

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

/-- The entire normalized saving before any prefix is added. This
quantity can be evaluated without choosing a stage prime set or l. -/
def markerSaving : ℝ :=
  let m := jetLoss d * (G:ℝ)^60
  let u := (G:ℝ)^60
  reducedCapacity d a id ∅ 0 m u -
    ((sys.W v.val a.κ₀).cost (beforePrefixes d a) -
      (sys.W v.val a.κ₀).cost ((XZ d a).background.scale (usedFraction G m u))) /
        normalizer (XZ d a)

/-- The positive exponents in the original mean all lie in the uniform
range. Keep their exact prefix credit and only lose the vanishing error. -/
theorem averagedCredit (hp : p ∈ b.pr) (h : calibrated d b U sys q) :
    smallLE (fun g => markerSaving d p v (q g) sys + prefixTerm d p g)
      (fun g => prefixMean g (priorBill d b (q g) sys p v)) := by
  intro ε hε
  filter_upwards [calibratedCredit d p v b U sys q hp h, fractionSmall d ε hε,
    eventually_gt_atTop 0] with g hg he hpos
  have hh : prefixMean g (fun l => markerSaving d p v (q g) sys +
        rTotal d * ((l:ℝ) * Real.log p.val)) ≤
      prefixMean g (fun l => priorBill d b (q g) sys p v l + ε) := by
    refine prefix_le_of_all fun l _ hl => ?_
    have hcap : ∀ m u : ℝ, reducedCapacity d (q g) id ∅ 0 m u =
        reducedCapacity d (q g) id ∅ l m u := by
      intro m u
      simp only [reducedCapacity,modulus,Finset.prod_empty,one_pow]
    unfold markerSaving
    dsimp only
    rw [hcap]
    exact (sub_le_iff_le_add.mp (hg l hl)).trans (add_le_add le_rfl he)
  rw [prefix_plus, prefix_const hpos, prefix_plus g (priorBill d b (q g) sys p v),
    prefix_const hpos] at hh
  exact hh

/-- Only the leaf estimate is needed after averaging. -/
theorem priorFromLeaves (hp : p ∈ b.pr) (h : calibrated d b U sys q)
    (leaves : smallLE (fun _ => leafHere d p v) (fun g => markerSaving d p v (q g) sys)) :
    priorEstimate d b sys q p v := by
  intro ε hε
  have hhalf : 0 < ε/2 := by positivity
  filter_upwards [averagedCredit d p v b U sys q hp h _ hhalf,
    leaves _ hhalf] with g hmean hleaf
  linarith only [hmean,hleaf]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.markerSaving
#print axioms Erdos366.Skeleton.Neutral.averagedCredit
#print axioms Erdos366.Skeleton.Neutral.priorFromLeaves
