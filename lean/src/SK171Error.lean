import SK171Tiles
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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G)
variable (Z : ScaledModel v.val a.κ₀) (M : ℕ) [NeZero M]
variable (F : JetRange (G := G) d p v M)

omit [IsGalois ℚ E] in
/-- Spectral 13319–13321. Once the fixed loss is below G^50, the
prefix term realizes the maximum, independently of place and length. -/
theorem fractionExact :
    ∀ᶠ g : ℕ in atTop, usedFraction g (jetLoss d * (g:ℝ)^60) ((g:ℝ)^60) *
      (g:ℝ)^110 = ((g:ℝ)^80)⁻¹ := by
  have large (t : ℝ) : ∀ᶠ g : ℕ in atTop, t ≤ (g:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)
  filter_upwards [large 1, large (jetLoss d)] with g hg hj
  have h0 : 0 < (g:ℝ) := zero_lt_one.trans_le hg
  have h50 : jetLoss d ≤ (g:ℝ)^50 := hj.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hg (by decide : 1 ≤ 50))
  have h : jetLoss d * (g:ℝ)^60 / (g:ℝ)^300 ≤ (g:ℝ)^60 / (g:ℝ)^250 := by
    rw [div_le_div_iff₀ (pow_pos h0 _) (pow_pos h0 _)]
    calc
      _ ≤ (g:ℝ)^50 * (g:ℝ)^60 * (g:ℝ)^250 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h50 (pow_pos h0 _).le)
          (pow_pos h0 _).le
      _ = _ := by ring
  rw [usedFraction,max_eq_right h]
  field_simp

omit [IsGalois ℚ E] in
/-- The normalized error is eventually within any positive budget. -/
theorem fractionSmall (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g : ℕ in atTop, usedFraction g (jetLoss d * (g:ℝ)^60) ((g:ℝ)^60) *
      (g:ℝ)^110 ≤ ε := by
  have large (t : ℝ) : ∀ᶠ g : ℕ in atTop, t ≤ (g:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)
  filter_upwards [fractionExact d,large 1,large ε⁻¹] with g he hg h
  have h80 : ε⁻¹ ≤ (g:ℝ)^80 := h.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hg (by decide : 1 ≤ 80))
  have h0 : 0 < (g:ℝ) := zero_lt_one.trans_le hg
  rw [he,← inv_inv ε,inv_le_inv₀ (pow_pos h0 _) (inv_pos.mpr hε)]
  exact h80

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fractionExact
#print axioms Erdos366.Skeleton.Neutral.fractionSmall
