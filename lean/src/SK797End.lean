import SK795End
import SK796End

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


open Finset Real Erdos366.Register
set_option maxHeartbeats 3500000
set_option maxRecDepth 19000
variable {h : ℕ} (s : Spacing.Data (h+1)) (d : Fin h → ℝ)
   (hd : ∀ j, 0 < d j) (i j : Fin h)

theorem ratio797 {a b D : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ D) :
    0 ≤ (b-a)/b ∧ (b-a)/b ≤ exp (-(a/D)) := by
  have hp := ha.trans_le hab
  refine ⟨div_nonneg (sub_nonneg.mpr hab) hp.le,?_⟩
  rw [sub_div,div_self hp.ne']
  linarith only [div_le_div_of_nonneg_left ha.le hp hb,add_one_le_exp (-(a/D))]

include hd

theorem factor797 :
    0 ≤ component795 s d i.castSucc j ∧
    component795 s d i.castSucc j ≤ (if i = j then 1/d i else 1) *
      exp ((if i = j then 1 else 0) - d j / denom796 s d i j) := by
  rcases lt_trichotomy j i with e|e|e
  · have hji := Fin.castSucc_lt_castSucc_iff.mpr e
    have hj : d j ≤ z789 s d i.castSucc - z789 s d j.castSucc := by
      have hu : z789 s d j.succ ≤ z789 s d i.castSucc :=
        (origin793 s d (fun k => (hd k).le)).1.monotone (Fin.le_def.mpr (Fin.lt_def.mp hji))
      have hw : 0 < s.m j.succ := sub_pos.mpr (s.width _)
      linarith only [hu,hw,step789 s d j]
    rw [before795 s d _ j hji,ite_eq_right e.ne',ite_eq_right e.ne',one_mul,zero_sub,
      show z789 s d i.castSucc - (z789 s d j.castSucc + d j) =
        z789 s d i.castSucc - z789 s d j.castSucc - d j by ring]
    apply ratio797 (hd _) hj
    rw [symmetry796,interval796 s d _ _ e.le]
    exact le_add_of_nonneg_right (hd _).le
  · subst j
    rw [after795 s d _ _ le_rfl,ite_eq_right (lt_irrefl _),self796,ite_eq_left rfl,ite_eq_left rfl,
      div_self (hd i).ne',sub_self,exp_zero,mul_one,
      show z789 s d i.castSucc + d i - z789 s d i.castSucc = d i by ring]
    exact ⟨div_nonneg zero_le_one (hd i).le,le_rfl⟩
  · have hij := Fin.castSucc_lt_castSucc_iff.mpr e
    have h₁ := (origin793 s d (fun k => (hd k).le)).1 hij
    rw [after795 s d _ _ hij.le,ite_eq_left hij,ite_eq_right e.ne,ite_eq_right e.ne,one_mul,zero_sub,
      interval796 s d _ _ e.le]
    have hh : d j ≤ z789 s d j.castSucc - z789 s d i.castSucc + d j := by linarith only [h₁]
    have hh₁ := ratio797 (hd j) hh le_rfl
    rw [add_sub_cancel_right] at hh₁
    rw [show z789 s d j.castSucc + d j - z789 s d i.castSucc =
        z789 s d j.castSucc - z789 s d i.castSucc + d j by ring]
    exact hh₁

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ratio797
#print axioms Erdos366.Skeleton.Neutral.factor797
