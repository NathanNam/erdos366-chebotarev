import SK785End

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


open Finset Real Erdos366.A6 Erdos366.Register
variable {k : ℕ} (s : Spacing.Data k) (t : Bands (Fin k))
set_option maxHeartbeats 3400000
set_option maxRecDepth 22000

def left787 (i j : Fin k) :=
  s.b i * log ((t.b i - t.a j) / (t.b i - t.b j)) -
  s.a i * log ((t.a i - t.a j) / (t.a i - t.b j))

def right787 (i j : Fin k) :=
  s.b i * log ((t.b j - t.b i) / (t.a j - t.b i)) -
  s.a i * log ((t.b j - t.a i) / (t.a j - t.a i))

theorem products787 (i : Fin k) (x : ℝ) (ha : t.a i ≤ x) (hb : x ≤ t.b i) :
    log (t.m i *
      (∏ j ∈ univ.filter (· < i), (x - t.a j) / (x - t.b j)) *
      (∏ j ∈ univ.filter (i < ·), (t.b j - x) / (t.a j - x))) =
    log (t.m i) +
      (∑ j ∈ univ.filter (· < i), log ((x - t.a j) / (x - t.b j))) +
      (∑ j ∈ univ.filter (i < ·), log ((t.b j - x) / (t.a j - x))) := by
  have hm : t.m i ≠ 0 := (sub_pos.mpr (t.width i)).ne'
  have hl (j) (hj : j ∈ univ.filter (· < i)) : (x - t.a j) / (x - t.b j) ≠ 0 := by
    have h := (t.sep (mem_filter.mp hj).2).trans_le ha
    exact (div_pos (sub_pos.mpr ((t.width j).trans h)) (sub_pos.mpr h)).ne'
  have hr (j) (hj : j ∈ univ.filter (i < ·)) : (t.b j - x) / (t.a j - x) ≠ 0 := by
    have h := hb.trans_lt (t.sep (mem_filter.mp hj).2)
    exact (div_pos (sub_pos.mpr (h.trans (t.width j))) (sub_pos.mpr h)).ne'
  rw [log_mul (mul_ne_zero hm (prod_ne_zero_iff.mpr hl)) (prod_ne_zero_iff.mpr hr),
    log_mul hm (prod_ne_zero_iff.mpr hl),log_prod hl,log_prod hr]

theorem row787 (hm : ∀ i, t.m i = s.m i) (i : Fin k) :
    s.b i * log (t.F i) - s.a i * log (t.Frev i) =
      s.m i * log (s.m i) +
      (∑ j ∈ univ.filter (· < i), left787 s t i j) +
      (∑ j ∈ univ.filter (i < ·), right787 s t i j) := by
  rw [Bands.F,Bands.Frev,products787 t i (t.b i) (t.width i).le le_rfl,
    products787 t i (t.a i) le_rfl (t.width i).le,hm]
  simp only [left787,right787,sum_sub_distrib,mul_add,mul_sum,Spacing.Data.m]
  ring

theorem expand787 (hm : ∀ i, t.m i = s.m i) :
    2*debit785 s t = (∑ i, s.m i * log (s.m i)) +
      ∑ i, ∑ j ∈ univ.filter (i < ·), (right787 s t i j + left787 s t j i) := by
  have hl : (∑ i, ∑ j ∈ univ.filter (· < i), left787 s t i j) =
      ∑ i, ∑ j ∈ univ.filter (i < ·), left787 s t j i := by
    simp only [sum_filter]
    rw [sum_comm]
  simp only [debit785,row787 s t hm,sum_add_distrib,hl]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.left787
#print axioms Erdos366.Skeleton.Neutral.right787
#print axioms Erdos366.Skeleton.Neutral.products787
#print axioms Erdos366.Skeleton.Neutral.row787
#print axioms Erdos366.Skeleton.Neutral.expand787
