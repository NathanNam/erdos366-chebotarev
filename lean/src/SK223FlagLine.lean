import SK221Weight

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


open OAI.NumberTheory.Transcendence.Arith.Gauge

/-- Full local flag weight on a matching line, zero elsewhere. -/
def lineFlag223 (u w : E) (T : Family E) : Place E → ℝ
  | .inf _ => 0
  | .fin v =>
    let t := T v.resPrime ⟨v,rfl⟩
    if u * t.f.j = w * t.f.i then t.w * Real.log v.resPrime.val else 0

omit [IsGalois ℚ E] in
theorem applyLineFlag223 (u w : E) (T : Family E) (p : Nat.Primes) (v : PPlace E p.val) :
    lineFlag223 u w T (.fin v.val) =
      if u * (T p v).f.j = w * (T p v).f.i then (T p v).w * Real.log p.val else 0 := by
  obtain ⟨v,hv⟩ := v
  obtain rfl : p = v.resPrime := Subtype.ext hv.symm
  rfl

omit [IsGalois ℚ E] in
theorem lineFlagMean223 (u w : E) (T : Family E) (hT : Wdata x y T) :
    HasMean (lineFlag223 u w T) (lineFlagMass u w T) := by
  refine chargeMean221 _ (fun p v =>
    if u * (T p v).f.j = w * (T p v).f.i then (T p v).w * Real.log p.val else 0)
    (fun _ => rfl) (applyLineFlag223 u w T) ?_
  obtain ⟨S,hS⟩ := hT.2
  exact ⟨S,fun p hp v => by simp [hS p hp v]⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lineFlag223
#print axioms Erdos366.Skeleton.Neutral.applyLineFlag223
#print axioms Erdos366.Skeleton.Neutral.lineFlagMean223
