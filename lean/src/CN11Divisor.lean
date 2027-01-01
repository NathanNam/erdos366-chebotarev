import CM11Final
namespace Erdos366.RestoreGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
open scoped Classical
open Set Filter NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.SplitDigits Erdos366.BatchGate Erdos366.DigitPrice
attribute [local instance] Erdos366.Columns.library_profiles
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {Ω : World Z.series} {I : Sector}
local notation "p" => v.resPrime.val

variable {s : Finset Gal(E/ℚ)} {m : Multiplier E}

/-- This holds also for a conjugate never used by the extra register. -/
theorem divides_prime (sp : Split E p) (gen : Generates (over v) s m)
    (g : Gal(E/ℚ)) : RingOfIntegers.mapRingHom g.toRingHom m.value ∣ (p : 𝓞 E) := by
  have hm : m.value ∣ (p : 𝓞 E) := by
    apply Ideal.mem_span_singleton.mp
    refine (SplitDigits.kernel sp gen _).mpr fun k _ => (coord_zero sp (over v) k _).mp ?_
    rw [map_natCast,ZMod.natCast_self]
  simpa only [map_natCast] using map_dvd (RingOfIntegers.mapRingHom g.toRingHom) hm

theorem size_bound (sp : Split E p) (gen : Generates (over v) s m)
    (g : Gal(E/ℚ)) :
    (p:ℝ)⁻¹ ≤ v.abv (RingOfIntegers.mapRingHom g.toRingHom m.value : E) := by
  obtain ⟨b,hb⟩ := divides_prime sp gen g
  have he := congrArg (algebraMap (𝓞 E) E) hb
  rw [map_natCast,map_mul] at he
  rw [← v.abv_resPrime,he,map_mul]
  exact mul_le_of_le_one_right (apply_nonneg _ _) (v.abv_le_one b)

theorem log_bound (sp : Split E p) (gen : Generates (over v) s m)
    (g : Gal(E/ℚ)) :
    -Real.log (v.abv (RingOfIntegers.mapRingHom g.toRingHom m.value : E)) ≤ Real.log p := by
  have hp : (0:ℝ) < p := by exact_mod_cast v.resPrime.property.pos
  have h := Real.log_le_log (inv_pos.mpr hp) (size_bound sp gen g)
  rw [Real.log_inv] at h
  exact neg_le.mp h

end
end Erdos366.RestoreGate
