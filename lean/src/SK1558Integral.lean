import SK1558Norm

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


open Erdos366.DigitPrice Erdos366.RunFactors Module Real
open scoped BigOperators NumberField

omit [IsGalois ℚ E] in
theorem factor1558 {J : Type} [Fintype J] (m : J → Multiplier E)
    (hr : ∃ z : ℤ, z ≠ 0 ∧ ∏ j, ((m j).value : E) = (z:E)) (σ : E →+* ℂ) :
    (∏ j, ‖σ (m j).value‖) =
      exp ((∑ j, log (Fintype.card (Residue (m j)))) / (finrank ℚ E:ℝ))
    := by
  by_cases h : IsGalois ℚ E
  · exact product1558 m hr σ
  obtain ⟨z,hn,hz⟩ := hr
  have hc : ∏ j, (m j).value = algebraMap ℤ (𝓞 E) z := by
    apply RingOfIntegers.coe_injective
    simpa only [RingOfIntegers.coe_eq_algebraMap,map_prod,algebraMap_int_eq,eq_intCast,
      map_intCast] using hz
  have total : (∏ j, Fintype.card (Residue (m j))) = z.natAbs^(finrank ℚ E) := by
    apply Nat.cast_injective (R:=ℤ)
    simp only [←norm1558,Nat.cast_prod,Nat.cast_pow,Int.natCast_natAbs]
    rw [← Finset.abs_prod,← map_prod, hc,Algebra.norm_algebraMap,RingOfIntegers.rank,
      abs_pow]
  have hpos : 0 < (finrank ℚ E:ℝ) := by exact_mod_cast finrank_pos
  have hn' : 0 < (z.natAbs:ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hn)
  have eq : (z.natAbs:ℝ) = |(z:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  have nz (j : J) (_ : j ∈ Finset.univ) : (Fintype.card (Residue (m j)):ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [← norm_prod,← map_prod σ,hz,map_intCast,Complex.norm_intCast,← log_prod nz,
    ← Nat.cast_prod,total,Nat.cast_pow,log_pow,mul_div_cancel_left₀ _ hpos.ne',
    exp_log hn',eq]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.factor1558
