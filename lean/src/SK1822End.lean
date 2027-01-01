import SK1817End
import CN11Earlier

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


open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.RunFactors
open Erdos366.DigitPrice Erdos366.DigitLifts
open scoped NumberField
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
omit [IsGalois ℚ E]
open Erdos366.RestoreGate Erdos366.RegisterGate
variable {v : FinPlace E} {κ M : ℝ} {β : Type}

theorem loss1822 (m : Multiplier E) (hd : m.value ∣ (v.resPrime.val : 𝓞 E))
    (hm : 0 < M) (hk : κ = M * Real.exp ((G:ℝ)/2)) (g : Gal(E/ℚ)) {r : ℝ}
    (hr : M * Real.exp G ≤ r) :
    κ * -Real.log (v.abv (RingOfIntegers.mapRingHom g.toRingHom m.value : E)) / r ≤
      slack G v.resPrime.val := by
  have dv : RingOfIntegers.mapRingHom g.toRingHom m.value ∣ (v.resPrime.val : 𝓞 E) := by
    simpa only [map_natCast] using map_dvd (RingOfIntegers.mapRingHom g.toRingHom) hd
  obtain ⟨b,hb⟩ := dv
  have he := congrArg (algebraMap (𝓞 E) E) hb
  rw [map_natCast,map_mul] at he
  have hp : (0:ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.property.pos
  have hsize : (v.resPrime.val:ℝ)⁻¹ ≤
      v.abv (RingOfIntegers.mapRingHom g.toRingHom m.value : E) := by
    rw [← v.abv_resPrime,he,map_mul]
    exact mul_le_of_le_one_right (apply_nonneg _ _) (v.abv_le_one b)
  have log := Real.log_le_log (inv_pos.mpr hp) hsize
  rw [Real.log_inv] at log
  have pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hκ : 0 ≤ κ := by rw [hk]; positivity
  rw [div_le_iff₀ pos,slack,mul_right_comm]
  exact (mul_le_mul_of_nonneg_left (neg_le.mp log) hκ).trans
    (mul_le_mul_of_nonneg_right (Erdos366.RestoreGate.ratio hk hr)
      (Real.log_nonneg (by exact_mod_cast v.resPrime.property.one_le)))

theorem full1822 {r : Entry β E} {R : List (Entry β E)} (h : r ∈ R) (q G : ℕ) :
    lost q G R r = slack G q := by
  have m : r.aut ∈ used R r.leaf :=
    Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h,rfl⟩,rfl⟩
  exact ite_eq_left m

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.loss1822
#print axioms Erdos366.Skeleton.Neutral.full1822
