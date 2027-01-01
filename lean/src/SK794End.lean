import SK793End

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


open Finset Erdos366.Register Erdos366.A6
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
variable {h : ℕ} (s : Spacing.Data (h+1)) (d e : Fin h → ℝ)

def pivot794 (z : Fin (h+1) → ℝ) (i : Fin (h+1)) :=
  s.m i *
    (∏ j ∈ univ.filter (· < i), (z i - (z j - s.m j)) / (z i - z j)) *
    (∏ j ∈ univ.filter (i < ·), (z j - z i) / (z j - s.m j - z i))

theorem compress794 (hd : ∀ i, 0 < d i) (he : ∀ i, e i ≤ d i) (hp : ∀ i, 0 ≤ e i)
    (i : Fin (h+1)) (hs : ∀ j, i < j → z789 s e i < z789 s e j - s.m j) :
    (spaced790 s d hd).F i ≤ pivot794 s (z789 s e) i := by
  let t := spaced790 s d hd
  let z := z789 s e
  have hm (j : Fin (h+1)) : t.b j - t.a j = s.m j := (match790 s d hd j).2
  have hw (j : Fin (h+1)) : 0 < s.m j := sub_pos.mpr (s.width j)
  have hz : StrictMono z := (origin793 s e hp).1
  have h₁ (j : Fin (h+1)) (hj : j < i) : 0 ≤ (t.b i - t.a j) / (t.b i - t.b j) :=
    div_nonneg (sub_nonneg.mpr (((t.width j).trans (t.sep hj)).trans (t.width i)).le)
      (sub_nonneg.mpr ((t.sep hj).trans (t.width i)).le)
  have h₂ (j : Fin (h+1)) (hj : i < j) : 0 ≤ (t.b j - t.b i) / (t.a j - t.b i) :=
    div_nonneg (sub_nonneg.mpr ((t.sep hj).trans (t.width j)).le) (sub_nonneg.mpr (t.sep hj).le)
  have h₃ (j : Fin (h+1)) (hj : j < i) :
      (t.b i - t.a j) / (t.b i - t.b j) ≤ (z i - (z j - s.m j)) / (z i - z j) := by
    have ht : 0 < t.b i - t.b j := sub_pos.mpr ((t.sep hj).trans (t.width i))
    have hdist : z i - z j ≤ t.b i - t.b j := distance793 s d e hd he hj
    rw [show t.b i - t.a j = (t.b i - t.b j) + s.m j by linarith only [hm j],
      show z i - (z j - s.m j) = z i - z j + s.m j by ring, add_div, add_div, div_self ht.ne',
      div_self (sub_pos.mpr (hz hj)).ne']
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (hw j).le (sub_pos.mpr (hz hj)) hdist)
  have h₄ (j : Fin (h+1)) (hj : i < j) :
      (t.b j - t.b i) / (t.a j - t.b i) ≤ (z j - z i) / (z j - s.m j - z i) := by
    have ht : 0 < t.a j - t.b i := sub_pos.mpr (t.sep hj)
    have hn : 0 < z j - s.m j - z i := sub_pos.mpr (hs j hj)
    have hdist : z j - z i ≤ t.b j - t.b i := distance793 s d e hd he hj
    have hle : z j - s.m j - z i ≤ t.a j - t.b i := by linarith only [hm j,hdist]
    rw [show t.b j - t.b i = t.a j - t.b i + s.m j by linarith only [hm j],
      show z j - z i = z j - s.m j - z i + s.m j by ring, add_div, add_div, div_self ht.ne',
      div_self hn.ne']
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (hw j).le hn hle)
  rw [Bands.F,(match790 s d hd i).2,pivot794]
  have h₅ := prod_le_prod₀ (s:=univ.filter (· < i))
    (fun j hj => h₁ j (mem_filter.mp hj).2) (fun j hj => h₃ j (mem_filter.mp hj).2)
  have h₆ := prod_le_prod₀ (s:=univ.filter (i < ·))
    (fun j hj => h₂ j (mem_filter.mp hj).2) (fun j hj => h₄ j (mem_filter.mp hj).2)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₅ (hw i).le) h₆
    (prod_nonneg fun j hj => h₂ j (mem_filter.mp hj).2)
    (mul_nonneg (hw i).le ((prod_nonneg fun j hj => h₁ j (mem_filter.mp hj).2).trans h₅))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pivot794
#print axioms Erdos366.Skeleton.Neutral.compress794
