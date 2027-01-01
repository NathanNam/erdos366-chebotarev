import SK1492Goals
import SK177Places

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


open Finset WindowPrice
open scoped BigOperators
attribute [local instance] Test1162.fx Test1162.nx
set_option maxHeartbeats 5200000
set_option maxRecDepth 28000

theorem psiNonneg1492 {s : ℝ} (h : 1 < s) : 0 ≤ modePsi s := by
  have hs := zero_lt_one.trans h
  have hd : 0 < s - 1 := sub_pos.mpr h
  have he : 0 ≤ 1 - Real.eulerMascheroniConstant :=
    sub_nonneg.mpr (Real.eulerMascheroniConstant_lt_two_thirds.le.trans (by norm_num))
  have hl : 0 ≤ Real.log (s/(s-1)) :=
    Real.log_nonneg ((one_le_div hd).mpr (sub_le_self _ zero_le_one))
  unfold modePsi
  refine div_nonneg ?_ (mul_nonneg (by norm_num) hd.le)
  refine (add_nonneg (add_nonneg (mul_nonneg hs.le he)
    (mul_nonneg hd.le hl)) (Real.log_nonneg h.le)).trans_eq ?_
  rw [Real.log_div hs.ne' hd.ne']
  ring

variable {K : Type} [Field K] [NumberField K]

theorem ordinaryNonneg1492 (T : Test1162 K) (i : Fin T.m) (φ : K →+* ℂ) :
    0 ≤ modeM1162 T i φ := by
  have hlo := (T.band i).pos
  have hlt := (T.band i).lt
  refine mul_nonneg (mul_nonneg (T.w i).cut.I.mass_pos.le
    (sub_nonneg.mpr (one_div_le_one_div_of_le hlo hlt.le))) ?_
  refine add_nonneg (Real.log_nonneg (Real.one_le_sqrt.mpr ?_))
    (psiNonneg1492 ((one_lt_div hlo).mpr hlt))
  exact le_add_of_nonneg_right (expect_nonneg fun _ _ => sq_nonneg _)

theorem extraNonneg1492 (b : Sheet1492 K) {κ : ℝ} (hk : 0 ≤ κ) :
    0 ≤ extraBill1492 b κ := by
  refine sum_nonneg fun w _ => mul_nonneg (Place.inf w).weight_pos.le ?_
  unfold extra1476
  refine sum_nonneg fun i _ => ?_
  split
  · exact le_rfl
  refine mul_nonneg hk ?_
  split
  · exact ordinaryNonneg1492 b.T i w.embedding
  · exact div_nonneg (mul_nonneg (b.T.w i).cut.I.mass_pos.le
      (Real.log_nonneg (by norm_num))) (b.T.band i).pos.le

theorem billing1492 (p : Plan d G) : stepThree1492 d p := by
  intro b C h
  have he : aggregate1478 b.F p.κ₀ explicit1486 + extraBill1492 b p.κ₀ =
      normalizer (Calibration.first d p) * archFee d p + C := by
    rw [h.1,h.2,archFee,mul_div_cancel₀ _ (norm177 d p).ne']
    rw [← add_assoc,add_comm (∑ a, ∑ i, ∑ l, currentCharge d p a i l)]
  exact ⟨(le_add_of_nonneg_right (extraNonneg1492 b p.pos.le)).trans_eq he, he⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.psiNonneg1492
#print axioms Erdos366.Skeleton.Neutral.ordinaryNonneg1492
#print axioms Erdos366.Skeleton.Neutral.extraNonneg1492
#print axioms Erdos366.Skeleton.Neutral.billing1492
