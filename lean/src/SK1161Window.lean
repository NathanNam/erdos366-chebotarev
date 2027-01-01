import SK1158Bill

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


open Finset WindowPrice Real
set_option maxHeartbeats 2200000

/- Domination on the full bill at scale zero. -/
omit [IsGalois ℚ E] in
theorem zeroScale1161 (a : Plan d G) (sys : WindowPrice.System E)
    (B : Test E (first d a).env) (hB : B.Taps)
    {J : Type} [Fintype J] (W : J → Win E (first d a).env) (I : J → Band)
    (H : J → ℝ) (v : FinPlace E) :
    let T := B + (first d a).markers + ∑ j, Test.win (W j) (I j) (H j)
    (sys.W v a.κ₀).cost T ≤ sys.C.cost T + dues1157 a.κ₀ W I v := by
  intro T
  have h : (B + (first d a).markers).Pure :=
    (Test.all_add _ _ _).mpr ⟨hB.pure,markerPure175 d a⟩
  have hz : (B + (first d a).markers).premium v a.κ₀ = 0 :=
    Test.premium_of fun w D t hw => Win.slope_one (h w D t hw).1
  refine (sys.dom_premium v a.pos T).trans (add_le_add le_rfl ?_)
  unfold T dues1157
  rw [map_add,hz,zero_add,map_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Test.win, Test.premium_run, Cmd.premium]
  have hs : 0 ≤ (W i).slope v a.κ₀ :=
    mul_nonneg a.pos.le (neg_nonneg.mpr (Real.log_nonpos (v.abv.nonneg _) (v.abv_le_one (W i).d)))
  have hwidth : (I i).width ≤ 1 / (I i).lo :=
    sub_le_self _ (one_div_nonneg.mpr ((I i).pos.trans (I i).lt).le)
  refine le_trans (mul_le_mul (Sector.mass_mono (W i).cut.le)
    (mul_le_mul_of_nonneg_left hwidth hs) (mul_nonneg hs (I i).width_pos.le)
    (W i).cut.I.mass_pos.le) ?_
  unfold Win.slope
  exact le_of_eq (by ring)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.zeroScale1161
