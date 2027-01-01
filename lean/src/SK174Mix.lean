import SK142Calls
import OAI.NumberTheory.Beal.WindowPrice.Recession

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

open WindowPrice

section
variable {Ω : Type} [Finite Ω] [Nonempty Ω] {A : Env Ω}
  (B M P X : Test E A) (sys : WindowPrice.System E)
  (v : FinPlace E) {κ : ℝ} (hκ : 0 < κ) {s a b : ℝ}

omit [IsGalois ℚ E] [NumberField E] [Finite Ω] [Nonempty Ω] in
private theorem complement89 (t : Test E A) (r : ℝ) :
    Test.Mix 1 1 (t.scale r) (t.scale (1-r)) t := by
  simpa only [Test.scale_one] using
    (Test.Mix.scale (a := 1) (b := 1) (r := r) (s := 1-r) (t := 1) t (by ring))

omit [IsGalois ℚ E] [NumberField E] [Finite Ω] [Nonempty Ω] in
private theorem residual89 (t : Test E A) (s r : ℝ) :
    Test.Mix (1-s) 1 t (t.scale (s-r)) (t.scale (1-r)) := by
  simpa only [Test.scale_one] using
    (Test.Mix.scale (a := 1-s) (b := 1) (r := 1) (s := s-r) (t := 1-r) t (by ring))

include hκ in
omit [IsGalois ℚ E] in
/-- Recession keeps both depths. The residual test has zero background
and tops s−a, s−b and s. No error is divided by a vanishing fraction. -/
theorem scaledRemainder89 (hX : X.Taps) (ha : a ≤ s) (hb : b ≤ s)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (sys.W v κ).cost (B + M + P + X) ≤
      (sys.W v κ).cost (B.scale s + M.scale a + P.scale b) +
      ((1-s) * sys.C.cost (B + M + P + X) +
        ((s-a) * sys.C.cost M + (s-b) * sys.C.cost P + s * sys.C.cost X)) := by
  have h₁ := sys.recession v hκ
    ((((complement89 B s).add (complement89 M a)).add
      (complement89 P b)).add (Test.Mix.pad_left X))
  have hv := (sys.W_transfer v hκ).cost_congr
    (t := B.scale s + M.scale a + P.scale b + X.scale 0)
    (t' := B.scale s + M.scale a + P.scale b) (fun L => by
      rw [Test.read_add, hX.pure.read_scale_zero, sup_bot_eq])
  rw [hv] at h₁
  refine h₁.trans (add_le_add le_rfl ?_)
  have h₂ := sys.C_mix (sub_nonneg.mpr hs') zero_le_one
    ((((residual89 B s s).add (residual89 M s a)).add
      (residual89 P s b)).add (residual89 X s 0))
  rw [sub_self, sub_zero, sub_zero, Test.scale_one, one_mul,
    add_assoc (B.scale 0) _ (P.scale (s-b)), add_assoc (B.scale 0) _ (X.scale s),
    sys.C_scale_zero_add] at h₂
  refine h₂.trans (add_le_add le_rfl ?_)
  rw [← sys.C_scale_nonneg (sub_nonneg.mpr ha),
      ← sys.C_scale_nonneg (sub_nonneg.mpr hb), ← sys.C_scale_nonneg hs]
  exact (sys.C_add_le _ _).trans (add_le_add (sys.C_add_le _ _) le_rfl)
end

/-- Costs in this lemma are already divided by the common normalizer.
The prior and extra tap errors are both multiplied by the fraction used. -/
theorem budgetTransfer89 {a b s A F X Y B W V M P K : ℝ}
    (ha : a ≤ s) (hb : b ≤ s) (hs : 0 ≤ s)
    (hm : M ≤ A) (hp : P ≤ F) (hx : X + 2 ≤ K)
    (hy : A + F - 2 ≤ Y - B)
    (hw : W ≤ V + ((1-s)*Y + ((s-a)*M + (s-b)*P + s*X))) :
    a*A + b*F - (V - s*B) - s*K ≤ (Y-B) - (W-B) := by
  linarith only [hw, mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy hs]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scaledRemainder89
#print axioms Erdos366.Skeleton.Neutral.budgetTransfer89
