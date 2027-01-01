import CM11Label
namespace Erdos366.SplitDigits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
open scoped Classical
open Set Filter NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.BatchGate Erdos366.DigitPrice
attribute [local instance] Erdos366.Columns.library_profiles
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {Ω : World Z.series} {I : Sector}
local notation "p" => v.resPrime.val

/-- The residue test for the literal integral labels, at every lab. -/
theorem int_small (Z : ScaledModel v κ) (i : Z.I) (z : ℤ) :
    (Z.lab i).av z < 1 ↔ (z : ZMod p) = 0 := by
  rw [← map_intCast Z.emb, Z.av_emb, ← v.norm_embedding, map_intCast,
    ← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap',
    ← Real.one_rpow (Z.t i), Real.rpow_lt_rpow_iff (norm_nonneg _) zero_le_one (Z.t_pos i),
    Padic.norm_intCast_lt_one_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- A possibly disconnected covering set suffices. There is no charge
for repeated directions and no need to select a fundamental domain. -/
theorem period_tap {D : Set ℝ} {t : ℝ} (hd : IsBand D) (hc : Covers p D)
    (x : Ω.Val (fun _ => ZMod p))
    (hx : Ω.Has (Z.win I .id 0 (rise 0 t D)) (fun j w => (x j w).val)) :
    Ω.At (up t) x := by
  refine Z.at_of_win hd ⟨1,one_pos,(pow_one _).symm⟩ hc
    (fun _ c => c.val) (Eventually.of_forall fun i => ⟨?_,?_,?_⟩) (I := I) ?_
  · exact fun _ => natCast_mem _ _
  · intro c
    simpa [ZMod.pow_card] using int_small Z i ((c.val:ℤ)^p - c.val)
  · intro c d hne
    refine le_antisymm ((Z.lab i).av_le_one
      (sub_mem (natCast_mem _ _) (natCast_mem _ _))) (not_lt.mp ?_)
    simpa [hne, sub_eq_zero] using int_small Z i ((c.val:ℤ) - d.val)
  · simpa only [ScaledModel.red, LocalModel.red_natCast] using hx

end
end Erdos366.SplitDigits
