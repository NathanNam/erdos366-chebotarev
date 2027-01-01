import CN11Divisor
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

theorem support (sp : Split E p) (gen : Generates (over v) s m)
    (g : Gal(E/ℚ)) :
    RingOfIntegers.mapRingHom g.toRingHom m.value ∈ v.asIdeal ↔ g ∈ s := by
  change m.value ∈ primeAt (over v) g ↔ _
  have hp : (primeAt (over v) g).IsPrime := (v.comap g.toRingHom).isPrime
  unfold Generates at gen
  rw [← Ideal.span_singleton_le_iff_mem,gen,hp.prod_le]
  constructor
  · rintro ⟨k,hk,le⟩
    have h : primeAt (over v) k = primeAt (over v) g :=
      (v.comap k.toRingHom).isMaximal.eq_of_le hp.ne_top le
    rwa [← distinct sp (over v) h]
  · exact fun h => ⟨g,h,le_rfl⟩

theorem conjugate_ne (m : Multiplier E) (g : Gal(E/ℚ)) :
    RingOfIntegers.mapRingHom g.toRingHom m.value ≠ 0 := by
  intro he
  have q := congrArg (fun x : 𝓞 E => (x:E)) he
  change g (m.value:E) = ((0 : 𝓞 E) : E) at q
  have h : (m.value:E) ≠ 0 := by exact_mod_cast m.ne
  exact h (g.injective (by simpa using q))

/-- Exact local loss, with no charge for automorphisms outside the new list. -/
theorem log_exact (sp : Split E p) (gen : Generates (over v) s m)
    (g : Gal(E/ℚ)) :
    -Real.log (v.abv (RingOfIntegers.mapRingHom g.toRingHom m.value : E)) =
    if g ∈ s then Real.log p else 0 := by
  by_cases hg : g ∈ s
  · rw [ite_eq_left hg]
    refine le_antisymm (log_bound sp gen g) ?_
    simpa using SplitDigits.drop (κ := 1) sp zero_le_one ((support sp gen g).mpr hg)
      (conjugate_ne m g)
  · rw [ite_eq_right hg,(v.abv_eq_one_iff _).mpr (mt (support sp gen g).mp hg),Real.log_one,neg_zero]

end
end Erdos366.RestoreGate
