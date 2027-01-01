import SK221Volume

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


open OAI.NumberTheory.Beal.NeutralSubstitution Global366.SymStep
open Erdos366.Skeleton.ShortRows Erdos366.DMap Global366.GainLink.Packet
open OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))

def total223 (D : Mesh) (s ρ : ℝ) : Place E → ℝ :=
  scalarCost183 (fun v : FinPlace E => constQ200 D (order221 D) s ρ v.resPrime)

def part223 (x y u w : E) (D : Mesh) (s ρ : ℝ) : Place E → ℝ
  | .inf _ => 0
  | .fin v => if u * frob v y = w * frob v x then total223 D s ρ (.fin v) else 0

def matching223 (x y u w : E) (D : Mesh) (s ρ : ℝ) : ℝ :=
  mean (part223 x y u w D s ρ)

omit [IsGalois ℚ E] in
theorem partMean223 (x y u w : E) (D : Mesh) (s ρ : ℝ) :
    HasMean (part223 x y u w D s ρ) (matching223 x y u w D s ρ) := by
  refine ⟨?_, rfl⟩
  have h : Light (total223 (E := E) D s ρ) := constLight200 E D (order221 D) s ρ
  rw [light_iff_eventually, Place.eventually_iff_fin] at h ⊢
  filter_upwards [h] with v hv
  simp only [part223,hv,ite_self]

omit [IsGalois ℚ E] in
theorem matchingLe223 (x y u w : E) (D : Mesh) {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ) :
    matching223 x y u w D s ρ ≤ ∑ m ∈ Finset.range D.N, (order221 D m : ℝ) *
      ∑ p ∈ cellPrimes183 D s ρ m, Real.log p.val := by
  refine (partMean223 x y u w D s ρ).le (constMean200 E D (order221 D) hs hρ) ?_
  rintro (v|v)
  · exact le_rfl
  rw [part223]
  split
  · exact le_rfl
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

omit [IsGalois ℚ E] in
theorem noMatch223 (x y u w : E) (D : Mesh) (s ρ : ℝ)
    (hh : ¬∃ g : Gal(E/ℚ), u * g y = w * g x) :
    matching223 x y u w D s ρ ≤ (0:ℝ) := by
  refine (partMean223 x y u w D s ρ).le (hasMean_arch 0) ?_
  rintro (v|v)
  · rw [arch_eq (by simp)]
    exact le_rfl
  rw [part223,ite_eq_right (fun h => hh ⟨frob v,h⟩),arch_eq_zero (by simp)]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.total223
#print axioms Erdos366.Skeleton.Neutral.part223
#print axioms Erdos366.Skeleton.Neutral.matching223
#print axioms Erdos366.Skeleton.Neutral.partMean223
#print axioms Erdos366.Skeleton.Neutral.matchingLe223
#print axioms Erdos366.Skeleton.Neutral.noMatch223
