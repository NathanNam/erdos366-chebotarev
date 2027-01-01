import SK776End
import SK792End
import SK799End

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


open Finset Matrix Real Erdos366.Register
set_option maxHeartbeats 5300000
set_option maxRecDepth 31000

theorem estimate800 {r H δ Z L Tr : ℝ} (hδ : 0 < δ)
    (hz : 0 < Z) (hL : 2*L ≤ H*δ) (hTr : Tr ≤ r + (r + H*δ)^2 / 2 * (H/δ)) :
    L + Tr / (2*Z^2) ≤ H*δ/2 + r/(2*Z^2) + H*(r+H*δ)^2/(4*δ*Z^2) := by
  refine le_trans (add_le_add (show L ≤ H*δ/2 by linarith only [hL])
    (div_le_div_of_nonneg_right hTr (by positivity : 0 ≤ 2*Z^2))) ?_
  apply le_of_eq
  field_simp
  ring

theorem spacing800 {h : ℕ} (s : Spacing.Data (h+1)) (Z : ℝ) (hz : 0 < Z) :
    s.result Z := by
  have hr : 0 < s.r := sum_pos (fun i _ => sub_pos.mpr (s.width i)) univ_nonempty
  let δ := s.r / sqrt (2*Z^2 + (h:ℝ)^2)
  have hδ : 0 < δ := (optimize776 hr hz (h:ℝ)).1
  have ho := (optimize776 hr hz (h:ℝ)).2
  obtain ⟨d,hd,hs,hl,ht⟩ := totals776 (x789 s) (compression789 s).1 hδ
  simp only [Fintype.card_fin] at hs hl ht
  obtain ⟨G,K,L,U,had,hq,hc,hg⟩ := metric785 s (spaced790 s d hd) (Nat.succ_pos h)
    (fun i => (match790 s d hd i).1) (fun i => (match790 s d hd i).2)
  simp only [Spacing.Data.result,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  refine ⟨G,K,L,U,had,hq,?_⟩
  rw [hc,← ho]
  refine estimate800 hδ hz ((loss792 s d hd).trans_eq hl) ?_
  refine hg.trans ((cap799 s d hd).trans (add_le_add le_rfl ?_))
  have hm : 0 ≤ ∑ j, d j := sum_nonneg fun i _ => (hd i).le
  have hv : 0 ≤ ∑ i, exp (1 - pressure775 (x789 s) d i) / d i :=
    sum_nonneg fun i _ => div_nonneg (exp_pos _).le (hd i).le
  exact mul_le_mul (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (add_nonneg hr.le hm) (add_le_add le_rfl hs) 2) (by norm_num))
    ht hv (by positivity)

theorem registered800 : Erdos366.Register.Spacing.s5_13 := by
  intro k hk
  cases k with
  | zero => exact False.elim ((Nat.lt_irrefl _) hk)
  | succ h => exact spacing800 (h:=h)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.estimate800
#print axioms Erdos366.Skeleton.Neutral.spacing800
#print axioms Erdos366.Skeleton.Neutral.registered800
