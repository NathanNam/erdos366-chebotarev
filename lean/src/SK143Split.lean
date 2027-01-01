import SK143Graph
import SK143Mean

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

variable (a : Plan d G) (sys : WindowPrice.System E)
  (p : Nat.Primes) (v : PPlace E p.val) (l : ℕ)

def mixedCold : ℝ :=
  Calibration.net (XZ d a) sys.C
    (mixedTest d a b.pr l (localBasis d b p v) (localDepth d b t U p v))

def mixedWarm : ℝ :=
  Calibration.net (XZ d a) (sys.W v.val a.κ₀)
    (mixedTest d a b.pr l (localBasis d b p v) (localDepth d b t U p v))

def zCost : ℝ := observedBase (spare d a) b.pr sys.C l

def warmShare : ℝ :=
  mixedWarm d b t U a sys p v l -
    Calibration.net (first d a) (sys.W v.val a.κ₀) (changed d b t U a l p v) -
    zCost d b a sys l

def coldChange : ℝ :=
  mixedCold d b t U a sys p v l -
    Calibration.net (first d a) sys.C (plain d b t U a l) - zCost d b a sys l

/-- Spectral 13289–13297. The reserve charge is subtracted in both
brackets. The mixed charge uses the same p, v, increments and packet. -/
theorem split_identity :
    saving d b t U a l sys p v =
      (mixedCold d b t U a sys p v l - mixedWarm d b t U a sys p v l)
      + warmShare d b t U a sys p v l - coldChange d b t U a sys p v l := by
  unfold saving warmShare coldChange
  ring

def priorBill : ℝ :=
  let m := jetLoss d * (G:ℝ)^60
  let u := (G:ℝ)^60
  reducedCapacity d a id b.pr l m u -
    reducedMean (XZ d a) (sys.W v.val a.κ₀) b.pr l m u -
    usedFraction G m u * (G:ℝ)^110

/-- Consume precisely the small-place instance of 8.9. -/
theorem fromSmall (h : atSmall d b t U a l sys) (hp : p ∈ b.pr) :
    priorBill d b a sys p v l + warmShare d b t U a sys p v l -
      coldChange d b t U a sys p v l ≤ saving d b t U a l sys p v := by
  rw [split_identity]
  exact sub_le_sub (add_le_add (h p hp v) le_rfl) le_rfl

def oldBill : ℝ :=
  let m := reciprocalCap d * Real.log p.val / p.val
  reducedCapacity d a (onX d) b.pr l m 0 -
    reducedMean (first d a) (sys.W v.val a.κ₀) b.pr l m 0 -
    usedFraction G m 0 * (G:ℝ)^110

/-- The large-place instance compares to the plain test. Keep its
identification with the flag test visible as a separate condition. -/
theorem fromLarge (h : atLarge d b t U a l sys) (hp : p ∈ large d a)
    (hz : Calibration.net (first d a) (sys.W v.val a.κ₀) (changed d b t U a l p v) =
      Calibration.net (first d a) (sys.W v.val a.κ₀) (plain d b t U a l)) :
    oldBill d b a sys p v l ≤ saving d b t U a l sys p v := by
  unfold saving
  rw [hz]
  exact h p hp v

end
end Erdos366.Skeleton.Neutral
