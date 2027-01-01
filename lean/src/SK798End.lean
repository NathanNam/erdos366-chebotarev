import SK797End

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


open Finset Real Erdos366.Register Erdos366.A6
set_option maxHeartbeats 3600000
set_option maxRecDepth 22000
variable {h : ℕ} (s : Spacing.Data (h+1)) (d : Fin h → ℝ) (hd : ∀ i, 0 < d i)
include hd

theorem product798 (i : Fin h) :
    ∏ j, component795 s d i.castSucc j ≤ exp (1 - pressure775 (x789 s) d i) / d i := by
  have h₁ := prod_le_prod₀ (s:=univ)
    (fun j _ => (factor797 s d hd i j).1) (fun j _ => (factor797 s d hd i j).2)
  rw [prod_mul_distrib,← exp_sum,sum_sub_distrib] at h₁
  refine h₁.trans_eq ?_
  simp [pressure775,denom796,div_eq_mul_inv,mul_comm]

theorem interior798 (i : Fin h) :
    (spaced790 s d hd).F i.castSucc ≤
      (s.r + ∑ j, d j)^2 / 4 * (exp (1 - pressure775 (x789 s) d i) / d i) := by
  have h := compress794 s d d hd (fun _ => le_rfl) (fun j => (hd j).le) i.castSucc
    (fun _ hij => gap793 s d hd hij)
  rw [telescope795] at h
  have he : second795 (z789 s d) i.castSucc (Fin.last _) =
      z789 s d (Fin.last _) - z789 s d i.castSucc := by
    rw [second795,ite_eq_right (Fin.castSucc_lt_last i).not_gt,ite_eq_left (Fin.castSucc_lt_last i)]
  rw [he] at h
  refine h.trans (mul_le_mul ?_ (product798 s d hd i)
    (prod_nonneg fun j _ => (factor797 s d hd i j).1) (by positivity))
  rw [(ends789 s d).2]
  linarith only [sq_nonneg (s.r + ∑ j, d j - 2*z789 s d i.castSucc)]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.product798
#print axioms Erdos366.Skeleton.Neutral.interior798
