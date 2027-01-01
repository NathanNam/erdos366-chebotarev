import SK221Frames
import SK221Weight
import SK200Const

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

omit [IsGalois ℚ E] in
theorem weightedVol221 (p : Nat.Primes) (v : PPlace E p.val) (hT : Wdata x y T)
    (s : ℝ) {ρ : ℝ} (hρ : 1 < ρ) :
    (weighted221 T σ p v s ρ).vol =
      (s * (1-ρ)/2) * ((T p v).w * Real.log p.val) := by
  let w := (T p v).w * Real.log p.val
  have hw : 0 ≤ w := mul_nonneg (hT.1 p v).2.1 (Real.log_natCast_nonneg _)
  rw [Box.vol,Fin.sum_univ_two]
  change s * min (w/2) (ρ*(w/2)) + s * min (-w/2) (ρ*(-w/2)) = _ * w
  have h : w/2 ≤ ρ * (w/2) := le_mul_of_one_le_left (by positivity) hρ.le
  rw [min_eq_left h, min_eq_right (show ρ * (-w/2) ≤ -w/2 by linarith only [h])]
  ring

def localVol221 (s ρ : ℝ) : Place E → ℝ
  | .inf _ => 0
  | .fin v => (boxes221 d T D σ s ρ v).vol

omit [IsGalois ℚ E] in
theorem exactVol221 (hT : Wdata x y T) {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ)
    (hw : ∀ p : Nat.Primes, (∃ m, ShortRows.resonant D s ρ p m) →
      ∀ v : PPlace E p.val, (T p v).w = 0) :
    HasMean (localVol221 d T D σ s ρ)
      (s * (1-ρ)/2 * flagMass T +
        ∑ m ∈ Finset.range D.N, (order221 D m : ℝ) *
          ∑ p ∈ cellPrimes183 D s ρ m, Real.log p.val) := by
  have hf := (HasMean.const_mul (s*(1-ρ)/2) (flagMean221 T hT)).add
    (constMean200 E D (order221 D) hs hρ)
  refine Eq.mp (congrArg (fun a : Place E → ℝ => HasMean a _) ?_) hf
  funext v
  rcases v with v | v
  · simp [localVol221,chargeFlag221,scalarCost183]
  let p := v.resPrime
  let w : PPlace E p.val := ⟨v,rfl⟩
  change s * (1-ρ)/2 * ((T p w).w * Real.log p.val) +
    (constQ200 D (order221 D) s ρ p : ℝ) * Real.log p.val =
    (atPlace221 d T D σ s ρ p w).vol
  by_cases hp : ∃ m, ShortRows.resonant D s ρ p m
  · have ht := hw p hp w
    rw [pole_eq221 d T D σ hs hρ w ht hp.choose_spec,
      constOn200 D (order221 D) hs hρ hp.choose_spec,ht,zero_mul,mul_zero,zero_add,
      Box.vol,Fin.sum_univ_two]
    exact (add_zero _).symm
  rw [constOff200 D _ hp,Nat.cast_zero,zero_mul,add_zero,atPlace221]
  by_cases ht : (T p w).w ≠ 0
  · rw [ite_eq_left ht,weightedVol221 T σ p w hT s hρ]
  rw [ite_eq_right ht,dite_eq_right hp,not_not.mp ht,zero_mul,mul_zero,Box.vol_std]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.weightedVol221
#print axioms Erdos366.Skeleton.Neutral.localVol221
#print axioms Erdos366.Skeleton.Neutral.exactVol221
