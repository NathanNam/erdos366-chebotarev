import SK784End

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


open Finset Erdos366.Register
set_option maxHeartbeats 2800000
variable {h : ℕ} (s : Spacing.Data (h+1)) (d : Fin h → ℝ)

def mass789 (i : Fin (h+1)) := ∑ j, if j ≤ i then s.m j else 0
def pad789 (i : Fin (h+1)) := ∑ j : Fin h, if j.castSucc < i then d j else 0
def z789 (i : Fin (h+1)) := mass789 s i + pad789 d i

theorem massStep789 (i : Fin h) :
    mass789 s i.succ = mass789 s i.castSucc + s.m i.succ := by
  have ht : ∑ j, (if i.succ = j then s.m j else 0) = s.m i.succ := by simp
  unfold mass789
  rw [← ht,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hc : i.castSucc.val = i.val := rfl
  have hs : i.succ.val = i.val + 1 := rfl
  split_ifs <;> first | ring1 | omega

theorem padStep789 (i : Fin h) :
    pad789 d i.succ = pad789 d i.castSucc + d i := by
  have ht : ∑ j, (if i = j then d j else 0) = d i := by simp
  unfold pad789
  rw [← ht,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hj : j.castSucc.val = j.val := rfl
  have hc : i.castSucc.val = i.val := rfl
  have hs : i.succ.val = i.val + 1 := rfl
  split_ifs <;> first | ring1 | omega

theorem ends789 :
    z789 s d 0 = s.m 0 ∧ z789 s d (Fin.last h) = s.r + ∑ j, d j := by
  have hlo (j : Fin (h+1)) : j ≤ 0 ↔ 0 = j :=
    ⟨fun e => le_antisymm (Fin.zero_le _) e,fun e => e.ge⟩
  have hl (j : Fin h) : ¬ j.castSucc < 0 := Fin.not_lt_zero _
  have he (j : Fin (h+1)) : j ≤ Fin.last h := Fin.le_last _
  have hu (j : Fin h) : j.castSucc < Fin.last h := Fin.castSucc_lt_last _
  simp [z789,Spacing.Data.r,mass789,pad789,hlo,hl,he,hu]

theorem step789 (i : Fin h) :
    z789 s d i.succ - s.m i.succ = z789 s d i.castSucc + d i := by
  simp only [z789,massStep789,padStep789]
  ring

theorem masses789 : StrictMono (mass789 s) ∧ Monotone (fun i => s.b i - mass789 s i) := by
  constructor
  · refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    rw [massStep789]
    exact lt_add_of_pos_right _ (sub_pos.mpr (s.width _))
  · refine Fin.monotone_iff_le_succ.mpr fun i => ?_
    rw [massStep789,Spacing.Data.m]
    linarith only [s.ordered i.castSucc i.succ rfl]

def x789 (m : Fin h) := mass789 s m.castSucc
def cut789 (m : Fin h) := s.b m.castSucc

theorem compression789 :
    Monotone (x789 s) ∧ Monotone (cut789 s) ∧
    ∀ m n, |x789 s n - x789 s m| ≤ |cut789 s n - cut789 s m| := by
  have hx : Monotone (x789 s) := fun _ _ e => (masses789 s).1.monotone (Fin.castSucc_le_castSucc_iff.mpr e)
  have hd {i j : Fin h} (e : i ≤ j) : x789 s j - x789 s i ≤ cut789 s j - cut789 s i := by
    have h₁ := (masses789 s).2 (Fin.castSucc_le_castSucc_iff.mpr e)
    unfold x789 cut789
    linarith only [h₁]
  have hz : Monotone (cut789 s) := fun _ _ e =>
    sub_nonneg.mp ((sub_nonneg.mpr (hx e)).trans (hd e))
  refine ⟨hx,hz,fun m n => ?_⟩
  rcases le_total m n with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr (hx e)),abs_of_nonneg (sub_nonneg.mpr (hz e))]
    exact hd e
  · rw [abs_sub_comm,abs_sub_comm (cut789 s n),
      abs_of_nonneg (sub_nonneg.mpr (hx e)),abs_of_nonneg (sub_nonneg.mpr (hz e))]
    exact hd e

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mass789
#print axioms Erdos366.Skeleton.Neutral.pad789
#print axioms Erdos366.Skeleton.Neutral.z789
#print axioms Erdos366.Skeleton.Neutral.massStep789
#print axioms Erdos366.Skeleton.Neutral.padStep789
#print axioms Erdos366.Skeleton.Neutral.ends789
#print axioms Erdos366.Skeleton.Neutral.step789
#print axioms Erdos366.Skeleton.Neutral.masses789
#print axioms Erdos366.Skeleton.Neutral.x789
#print axioms Erdos366.Skeleton.Neutral.cut789
#print axioms Erdos366.Skeleton.Neutral.compression789
