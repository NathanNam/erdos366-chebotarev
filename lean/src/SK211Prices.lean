import SK202Late
import SK158Layer
import SK183BandFacts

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Beal.NeutralSubstitution

/-- A single damping constant for all bands, short sheets, primes
and columns. The extra unit keeps strict positivity for an empty L. -/
def priceK211 : ℝ := ((Fintype.card L : ℝ)+1) / d.mesh.z 0

omit [IsGalois ℚ E] in
theorem priceKPos211 : 0 < priceK211 d :=
  div_pos (by positivity) d.mesh.positive

omit [IsGalois ℚ E] in
/-- The unscaled band used on the arithmetic jet side has exactly
the two endpoint bounds required by the half-open cell calculation.
The cost estimate holds uniformly at every order in the presentation,
before choosing any of the finite bands. -/
theorem prices211 {δ : ℝ} (hδ : 0 < δ) (j : ℕ) (p : Nat.Primes) {m : ℕ}
    (hm : resonant d.mesh ((Real.exp δ)^j) (Real.exp δ) p m) :
    let D := logBand hδ (δ*j)
    let u := (d.mesh.z m + d.mesh.z (m+1))/2
    let z := damp202 (priceK211 d) p
    0 < z ∧ 0 < d.mesh.z m ∧ 0 < u ∧ d.mesh.z m ≤ D.lo/p.val ∧
      D.hi/p.val ≤ d.mesh.z (m+1) ∧
      (∀ q : ℕ, q ≤ Fintype.card L → (q:ℝ)*Real.log p.val ≤ z*D.lo) ∧
      (∀ (g : Gal(E/ℚ)) (k : Coord n S), finalOrders d.scalar n g u k ≤ Fintype.card L) := by
  intro D u z
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have hlog := Real.log_pos hp
  have hz : 0 < z := mul_pos (priceKPos211 d) (div_pos hlog (zero_lt_one.trans hp))
  have hl := bandPos183 d.mesh hm.1.le
  have hu : 0 < u := hl.trans (bandMid183 d.mesh hm.1).1
  have hlo : D.lo = Real.exp δ ^ j := by
    rw [show D = logBand hδ (δ*j) from rfl,logBand_lo,mul_comm,Real.exp_nat_mul]
  have hhi : D.hi = Real.exp δ * Real.exp δ ^ j := by
    rw [show D = logBand hδ (δ*j) from rfl,logBand_hi,mul_comm δ,Real.exp_nat_mul]
  have hm' : d.mesh.z m ≤ D.lo/p.val := by rw [hlo];exact hm.2.1
  refine ⟨hz,hl,hu,hm',by rw [hhi];exact hm.2.2,?_,fun g k => levelBound d g hu k⟩
  intro q hq
  have hbase : d.mesh.z 0 ≤ D.lo/p.val :=
    (d.mesh.increasing.monotoneOn (Nat.zero_le _) hm.1.le (Nat.zero_le m)).trans hm'
  calc
    (q:ℝ)*Real.log p.val ≤ (priceK211 d * (D.lo / p.val))*Real.log p.val := by
      refine mul_le_mul_of_nonneg_right ?_ hlog.le
      calc
        (q:ℝ) ≤ Fintype.card L := by exact_mod_cast hq
        _ ≤ (Fintype.card L:ℝ)+1 := le_add_of_nonneg_right zero_le_one
        _ = priceK211 d * d.mesh.z 0 :=
          (div_mul_cancel₀ _ d.mesh.positive.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hbase (priceKPos211 d).le
    _ = z * D.lo := by unfold z damp202; ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.priceK211
#print axioms Erdos366.Skeleton.Neutral.priceKPos211
#print axioms Erdos366.Skeleton.Neutral.prices211
