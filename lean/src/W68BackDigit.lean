import R68Source

namespace Erdos366.First
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Jets Erdos366.Action Erdos366.Cyclic Erdos366.Rho
variable {E : Type} [Field E] [NumberField E] {n J L m : ℕ} {b : Set ℝ}

/-- The literal residue digits obey the ambient lab separation tests, as in Jets/Tap. -/
theorem digit_small (i : Z.I) (z : ℤ) :
    (Z.lab i).av z < 1 ↔ (z : ZMod p) = 0 := by
  rw [← map_intCast Z.emb, Z.av_emb, ← v.norm_embedding, map_intCast,
    ← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap',
    ← Real.one_rpow (Z.t i), Real.rpow_lt_rpow_iff (norm_nonneg _) zero_le_one (Z.t_pos i),
    Padic.norm_intCast_lt_one_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem digit_saturation (hf : Window 0 f) {s : Set ℝ} (hi : Inside p s)
    (hs : ∀ r, 0 < r → r ∉ s → f r = 0) (I : Sector) :
    measureRead (Z.win I .id 0 f) (fun j (x : ZMod p) => (x.val : Z.R j)) =
      (Z.win I .id 0 f).len := by
  obtain ⟨D,hsub,hD,hc,hlen⟩ := hi
  obtain ⟨t,ht⟩ := hf.bdd
  have ht0 := (hf.le zero_lt_one).trans (ht 1 zero_lt_one)
  apply read_interval (Z.tap_le_win_zero hf.toRadial)
      (Z.win_mono hf.toRadial (hD.window_rise 0 t).toRadial ?_)
  · have hh : ∀ i : Z.I, (∀ x : ZMod p, (x.val : Z.B) ∈ (Z.lab i).O) ∧
        (∀ x : ZMod p, (Z.lab i).av ((x.val : Z.B) ^ Nat.card (ZMod p) - x.val) < 1) ∧
        (∀ x y : ZMod p, x ≠ y → (Z.lab i).av ((x.val : Z.B) - y.val) = 1) := by
      intro i
      refine ⟨fun _ => natCast_mem _ _,?_,?_⟩
      · intro c
        rw [Nat.card_eq_fintype_card,ZMod.card]
        simpa [ZMod.pow_card] using digit_small Z i ((c.val:ℤ)^p - c.val)
      · intro c d hne
        refine le_antisymm ((Z.lab i).av_le_one
          (sub_mem (natCast_mem _ _) (natCast_mem _ _))) (not_lt.mp ?_)
        simpa [hne,sub_eq_zero] using digit_small Z i ((c.val:ℤ) - d.val)
    simpa only [ScaledModel.red,LocalModel.red_natCast] using
      (rectangle Z (I:=I) ht0 hD hc hlen (fun _ x => x.val) hh)
  intro r hr
  by_cases h : r ∈ D
  · rw [rise_of_mem _ _ h,max_eq_right ht0]
    exact ht r hr
  rw [rise_of_notMem _ _ h,hs r hr (mt (@hsub r) h)]

end
end Erdos366.First
