import SK160End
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

/-- The saving in the reduced test itself, averaged over the places of
one prime. The prefix top is zero. No asymptotic error is included. -/
def oldCredit (l : ℕ) (p : Nat.Primes) : ℝ :=
  let m := reciprocalCap d * Real.log p.val / p.val
  ∑ v : PPlace E p.val, v.place.weight *
    (reducedCapacity d a (onX d) b.pr l m 0 -
     reducedMean (first d a) (sys.W v.val a.κ₀) b.pr l m 0)

def oldLoss : ℝ :=
  reciprocalCap d / (G:ℝ)^190 * ∑ p ∈ large d a, Real.log p.val / (p.val:ℝ)

omit [IsGalois ℚ E] in
theorem oldCap_pos : 0 < reciprocalCap d := by
  exact div_pos (by positivity) d.mesh.positive

omit [IsGalois ℚ E] in
theorem old_error_factor (p : Nat.Primes) (hG : 0 < G) :
    usedFraction G (reciprocalCap d * Real.log p.val / p.val) 0 * (G:ℝ)^110 =
      reciprocalCap d / (G:ℝ)^190 * (Real.log p.val / p.val) := by
  have hc := oldCap_pos d
  have hp : 1 ≤ (p.val:ℝ) := by exact_mod_cast p.property.one_le
  have hl := Real.log_nonneg hp
  rw [usedFraction,zero_div,max_eq_left (by positivity)]
  have hp' : 0 < (p.val:ℝ) := by linarith
  field_simp

/-- Exact multiplicity: one error per rational prime after summing all
normalized place weights. This holds at each prefix before averaging. -/
theorem old_split (l : ℕ) (hG : 0 < G) :
    weighted E (large d a) (fun p v => oldBill d b a sys p v l) =
      (∑ p ∈ large d a, oldCredit d b a sys l p) - oldLoss d a := by
  unfold oldLoss weighted
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [oldBill,oldCredit,old_error_factor d p hG,mul_sub,sum_sub_distrib]
  congr 1
  rw [← sum_mul,Global366.sum_weights,one_mul]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oldCredit
#print axioms Erdos366.Skeleton.Neutral.oldLoss
#print axioms Erdos366.Skeleton.Neutral.oldCap_pos
#print axioms Erdos366.Skeleton.Neutral.old_error_factor
#print axioms Erdos366.Skeleton.Neutral.old_split
