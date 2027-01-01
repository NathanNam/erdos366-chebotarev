import SK249Table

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

omit [IsGalois ℚ E] in
/-- Subtract the matching contribution place by place. The local order
is taken from the actual arithmetic label, even above ramified primes. -/
theorem offMean249 (D : Mesh) (g : Gal(E/ℚ)) {s ρ : ℝ} (hs : 0 < s) (hr : 1 < ρ) :
    HasMean (scalarCost183 (quota249 D (off249 x y D g) s ρ))
      ((∑ m ∈ Finset.range D.N, (order221 D m : ℝ) *
        ∑ p ∈ cellPrimes183 D s ρ m, Real.log p.val) -
        matching223 x y (g x) (g y) D s ρ) := by
  have hcost : scalarCost183 (quota249 D (off249 x y D g) s ρ) =
      fun v => total223 D s ρ v - part223 x y (g x) (g y) D s ρ v := by
    funext v
    cases v with
    | inf v => simp only [total223, scalarCost183, part223, sub_zero]
    | fin v =>
      by_cases h : g x * frob v y = g y * frob v x
      · rw [part223, ite_eq_left h, sub_self, scalarCost183, quota249, constQ200]
        split <;> simp [off249, h]
      · rw [part223, ite_eq_right h, sub_zero]
        simp only [total223, scalarCost183, quota249, constQ200, off249, ite_eq_right h]
  rw [hcost]
  exact (constMean200 E D (order221 D) hs hr).sub (partMean223 x y (g x) (g y) D s ρ)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.offMean249
