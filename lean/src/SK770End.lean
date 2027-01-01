import SK769End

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
variable {D : Type} [LinearOrder D] (x d e : D → ℝ) {r : ℝ}
set_option maxHeartbeats 4400000
set_option maxRecDepth 28000

def piece770 (S : Finset D) (a u : ℝ) (j : D) :=
  d j / (a + (x j - u) + ∑ k ∈ S.filter (· ≤ j), d k)

theorem first770 {S : Finset D} {i : D} (hi : ∀ j ∈ S, i < j) (a u : ℝ) :
    piece770 x d (insert i S) a u i = d i / (a + (x i-u) + d i) := by
  have hs : (insert i S).filter (· ≤ i) = {i} := by
    ext j
    simp only [mem_filter,mem_insert,mem_singleton]
    exact ⟨fun h => h.1.resolve_right (fun hj => (hi j hj).not_ge h.2),
      fun h => ⟨.inl h,h.le⟩⟩
  rw [piece770,hs,sum_singleton]

theorem next770 {S : Finset D} {i : D} (hi : ∀ j ∈ S, i < j) (a u : ℝ)
    {j : D} (hj : j ∈ S) :
    piece770 x d (insert i S) a u j =
    piece770 x d S (a + (x i-u) + d i) (x i) j := by
  have h : i ∉ S := fun h => (hi i h).false
  have hn : i ∉ S.filter (· ≤ j) := fun hm => h (mem_filter.mp hm).1
  rw [piece770,piece770,filter_insert,ite_eq_left (hi j hj).le,sum_insert hn]
  ring

theorem side770 (hr : 1 < r) (hx : Monotone x)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hde : ∀ i, d i ≤ r * e i) (hed : ∀ i, e i ≤ r * d i)
    (S : Finset D) (a b u : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ r*b) (hu : ∀ i ∈ S, u ≤ x i) :
    let v := ∑ j ∈ S, (piece770 x e S b u j - r * piece770 x d S a u j)
    v ≤ pot768 r (b/a) ∧ (S.Nonempty → v < pot768 r (b/a)) := by
  induction S using Finset.induction_on_min generalizing a b u with
  | empty =>
    have hn : 1 ≤ r*(b/a) := by
      rw [← mul_div_assoc]
      exact (one_le_div ha).mpr hab
    exact ⟨by rw [sum_empty]; exact (ceiling768 hr hn).1,fun h => (not_nonempty_empty h).elim⟩
  | insert i S hi ih =>
    have hn : i ∉ S := fun h => (hi i h).false
    have ht := sub_nonneg.mpr (hu i (mem_insert_self _ _))
    have ha' := add_pos_of_pos_of_nonneg ha ht
    have hb' := add_pos_of_pos_of_nonneg hb ht
    have hab' : a+(x i-u) ≤ r*(b+(x i-u)) := by
      linarith only [hab,mul_nonneg (sub_nonneg.mpr hr.le) ht]
    have he₀ := ratio769 hr ha' hb' (hd i) (he i) hab' (hde i) (hed i)
    have hrest := (ih (a+(x i-u)+d i) (b+(x i-u)+e i) (x i)
      (add_pos ha' (hd i)) (add_pos hb' (he i))
      (by linarith only [hab',hde i]) (fun j hj => hx (hi j hj).le)).1
    have hstep : (∑ j ∈ insert i S, (piece770 x e (insert i S) b u j -
        r * piece770 x d (insert i S) a u j)) < pot768 r (b/a) := by
      rw [sum_insert hn,first770 x e hi,first770 x d hi]
      have htail : (∑ j ∈ S, (piece770 x e (insert i S) b u j -
          r * piece770 x d (insert i S) a u j)) =
          ∑ j ∈ S, (piece770 x e S (b+(x i-u)+e i) (x i) j -
            r * piece770 x d S (a+(x i-u)+d i) (x i) j) := by
        refine sum_congr rfl fun j hj => ?_
        rw [next770 x e hi _ _ hj,next770 x d hi _ _ hj]
      rw [htail]
      linarith only [he₀,hrest,shift769 (b:=b) hr ha ht]
    exact ⟨hstep.le,fun _ => hstep⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.piece770
#print axioms Erdos366.Skeleton.Neutral.first770
#print axioms Erdos366.Skeleton.Neutral.next770
#print axioms Erdos366.Skeleton.Neutral.side770
