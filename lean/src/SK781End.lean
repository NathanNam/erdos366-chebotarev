import SK775End
import SK778End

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


open Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 27000
variable {H : Type} [LinearOrder H] [Fintype H]
  (z d : H → ℝ) {a b : ℝ} {m n : H}
attribute [local instance] Fintype.toLocallyFiniteOrder

def cuts781 (a b : ℝ) := univ.filter (fun j => a ≤ z j ∧ z j ≤ b)

def extra781 (a b : ℝ) := ∑ k ∈ cuts781 z a b, d k

theorem positive781 (hd : ∀ k, 0 < d k) (m n : H) : 0 < span775 d m n := by
  have h : m ∈ Icc (min m n) (max m n) := mem_Icc.mpr ⟨min_le_left _ _,le_max_left _ _⟩
  exact (hd m).trans_le (single_le_sum (f:=d) (fun k _ => (hd k).le) h)

theorem span781 (hz : Monotone z) (hd : ∀ k, 0 < d k)
    (hm : m ∈ cuts781 z a b) (hn : n ∈ cuts781 z a b) :
    span775 d m n ≤ extra781 z d a b := by
  obtain ⟨ha,hb⟩ := (mem_filter.mp hm).2
  obtain ⟨hc,hf⟩ := (mem_filter.mp hn).2
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => (hd k).le)
  intro k hk
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  have h₁ : a ≤ z (min m n) := by rw [hz.map_min]; exact le_min ha hc
  have h₂ : z (max m n) ≤ b := by rw [hz.map_max]; exact max_le hb hf
  exact mem_filter.mpr ⟨mem_univ _,h₁.trans (hz hl),(hz hu).trans h₂⟩

theorem split781 (hz : Monotone z) (hd : ∀ k, 0 < d k)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (a b : ℝ) :
    (extra781 z d a b)^2 * change778 (loss777 (extra781 z d a b)) (b-a) u v ≤
    ∑ m ∈ cuts781 z a b, ∑ n ∈ cuts781 z a b,
      d m * d n * change778 (loss777 (span775 d m n)) (b-a) u v := by
  let F := change778 (loss777 (extra781 z d a b)) (b-a) u v
  have he : (extra781 z d a b)^2 * F =
      ∑ m ∈ cuts781 z a b, ∑ n ∈ cuts781 z a b, d m * d n * F := by
    rw [sq,extra781]
    simp only [← sum_mul,← mul_sum]
  rw [he]
  refine sum_le_sum fun m hm => sum_le_sum fun n hn => ?_
  have h := (mem_filter.mp hm).2
  exact mul_le_mul_of_nonneg_left (compare778 (positive781 d hd m n)
    (span781 z d hz hd hm hn) (sub_nonneg.mpr (h.1.trans h.2)) hu hv)
    (mul_nonneg (hd m).le (hd n).le)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cuts781
#print axioms Erdos366.Skeleton.Neutral.extra781
#print axioms Erdos366.Skeleton.Neutral.positive781
#print axioms Erdos366.Skeleton.Neutral.span781
#print axioms Erdos366.Skeleton.Neutral.split781
