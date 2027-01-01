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

open Global366.GainLink.Packet

def rTotal : ℝ := ∑ i : ↥d.positiveMass, R (counts d.marked i.val)

def leafHere (p : Nat.Primes) (v : PPlace E p.val) : ℝ :=
  ∑ i : ↥d.positiveMass, ∑ l : L,
    fullContactAt (d.mesh.z 0) d.mesh.M v (SlotEnergy.indicator d.marked i.val l) / share d l

def leafTotal : ℝ :=
  ∑ i : ↥d.positiveMass, ∑ l : L,
    d.mesh.C (SlotEnergy.indicator d.marked i.val l) / share d l

def pivotPart : ℝ := ∑ h, t h * graphB d h

def overlap (p : Nat.Primes) (v : PPlace E p.val) : ℝ :=
  pivotPart d t + graphVolume d b p v - graphNu d b p v - packetContactAt d p v

def coldCap (p : Nat.Primes) (v : PPlace E p.val) : ℝ :=
  Module.finrank ℚ E * graphFlag d b p v + pivotPart d t

def widthMean (a : Plan d G) : ℝ := (∑ α, a.width α) / a.A

def ellMean (a : Plan d G) (l : L) : ℝ :=
  (∑ α, ∑ z ∈ a.old α, if z.1 = l then logSize z.2.2 else 0) / a.A

def oldTotal (a : Plan d G) : ℝ :=
  ∑ i : ↥d.positiveMass, ∑ l : L,
    R (SlotEnergy.indicator d.marked i.val l) * ellMean d a l /
      ((Module.finrank ℚ E : ℝ) * share d l)

def logPrefix (G : ℕ) : ℝ := prefixMean G (fun l => Real.log (modulus b.pr l))

def prefixTerm (p : Nat.Primes) (G : ℕ) : ℝ :=
  prefixMean G (fun l => rTotal d * (l * Real.log p.val))

def weighted (K : Type) [Field K] [NumberField K] (s : Finset Nat.Primes)
    (f : (p : Nat.Primes) → PPlace K p.val → ℝ) : ℝ :=
  ∑ p ∈ s, ∑ v : PPlace K p.val, v.place.weight * f p v

omit [IsGalois ℚ E] in
theorem weighted_pm (s : Finset Nat.Primes)
    (f : (p : Nat.Primes) → PPlace E p.val → ℕ → ℝ) :
    prefixMean G (fun l => weighted E s (fun p v => f p v l)) =
    weighted E s (fun p v => prefixMean G (f p v)) := by
  unfold weighted
  rw [prefix_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [prefix_sum]
  exact Finset.sum_congr rfl fun v _ => prefix_smul G _ (f p v)

omit [IsGalois ℚ E] in
theorem weighted_le (s : Finset Nat.Primes)
    {f g : (p : Nat.Primes) → PPlace E p.val → ℝ}
    (h : ∀ p ∈ s, ∀ v, f p v ≤ g p v) :
    weighted E s f ≤ weighted E s g :=
  Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (h p hp v) v.place.weight_pos.le

omit [IsGalois ℚ E] in
theorem weighted_small (s : Finset Nat.Primes)
    (f g : (p : Nat.Primes) → PPlace E p.val → ℕ → ℝ)
    (h : ∀ p ∈ s, ∀ v, smallLE (f p v) (g p v)) :
    smallLE (fun G => weighted E s (fun p v => f p v G))
      (fun G => weighted E s (fun p v => g p v G)) := by
  unfold weighted
  refine smallLE.sum s (fun p G => ∑ v : PPlace E p.val, v.place.weight * f p v G)
    (fun p G => ∑ v : PPlace E p.val, v.place.weight * g p v G) fun p hp => ?_
  exact smallLE.sum Finset.univ (fun v G => v.place.weight * f p v G)
    (fun v G => v.place.weight * g p v G) (fun v _ => (h p hp v).scale v.place.weight_pos)

end
end Erdos366.Skeleton.Neutral
