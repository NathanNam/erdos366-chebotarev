import SK143Small
import SK143Disjoint

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8000

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ)

variable (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G)
  (p : Nat.Primes) (v : PPlace E p.val)

/-- Only at unweighted places actually selected at G. -/
def changeAtZero : Prop :=
  ∀ᶠ G : ℕ in atTop, ∀ l : ℕ, 1 ≤ l → l ≤ G^40 →
    ∀ p ∈ large d (q G), ∀ v : PPlace E p.val, (b.family p v).w = 0 →
      Calibration.net (first d (q G)) (sys.W v.val (q G).κ₀)
        (changed d b t U (q G) l p v) =
      Calibration.net (first d (q G)) (sys.W v.val (q G).κ₀)
        (plain d b t U (q G) l)

/-- The reduced prior bills on the growing set are summed before
taking a limit. A separate error per prime would not suffice. -/
def oldEstimate : Prop :=
  smallLE (fun G => oldTotal d (q G))
    (fun G => prefixMean G (fun l => weighted E (large d (q G))
      (fun p v => oldBill d b (q G) sys p v l)))

def variableSavings (G : ℕ) : ℝ :=
  weighted E (large d (q G)) (fun p v => localMean d b t U sys q p v G)

theorem allLarge (hs : support d b) (hcal : calibrated d b U sys q)
    (hc : combinedAt d b t U sys q) (hz : changeAtZero d b t U sys q)
    (ho : oldEstimate d b sys q) :
    smallLE (fun G => oldTotal d (q G)) (variableSavings d b t U sys q) := by
  intro ε hε
  filter_upwards [hc, hz, ho ε hε, disjointLarge d b.pr q hcal.2.1.1] with G hG he h₁ hd
  refine h₁.trans (add_le_add ?_ le_rfl)
  unfold variableSavings localMean
  rw [← weighted_pm (f := fun p v l => saving d b t U (q G) l sys p v)]
  refine prefix_le_of_all fun l hl hu => weighted_le _ fun p hp v => ?_
  have hn : p ∉ b.pr := fun e => Finset.disjoint_left.mp hd e hp
  exact fromLarge d b t U (q G) sys p v l (hG.2.2 l hl hu).2.1 hp
    (he l hl hu p hp v (hs.2 p hn v).1)

def coldPrice (G : ℕ) : ℝ :=
  prefixMean G (fun l =>
    Calibration.net (first d (q G)) sys.C (lower d b t U (q G) l) -
    Calibration.net (first d (q G)) sys.C (plain d b t U (q G) l))

theorem compareMeans (hcal : calibrated d b U sys q) (hc : combinedAt d b t U sys q) :
    ∀ᶠ G : ℕ in atTop,
      fixedSavings d b t U sys q G + variableSavings d b t U sys q G ≤
        coldPrice d b t U sys q G + archFee d (q G) := by
  filter_upwards [hc,disjointLarge d b.pr q hcal.2.1.1,eventually_gt_atTop 0] with G hG hd hg
  have h := hG.2.1
  unfold allowance at h
  rw [prefix_plus, prefix_const hg] at h
  refine le_trans (le_of_eq ?_) h
  change _ = prefixMean G (fun l => weighted E (b.pr ∪ large d (q G))
      (fun p v => saving d b t U (q G) l sys p v))
  rw [weighted_pm (f := fun p v l => saving d b t U (q G) l sys p v)]
  unfold fixedSavings variableSavings localMean weighted
  rw [Finset.sum_union hd]

end
end Erdos366.Skeleton.Neutral
