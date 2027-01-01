import SK1461End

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


open Real Finset Erdos366.Register
set_option maxHeartbeats 4000000
set_option maxRecDepth 29000

variable {k : ℕ} (s : Spacing.Data k)

theorem mass1462 (U : Finset (Fin k)) : 0 ≤ ∑ i ∈ U, s.m i :=
  sum_nonneg fun i _ => (sub_pos.mpr (s.width i)).le

theorem split1462 (w a b c : ℝ) :
    cell1461 w (a+b) c = cell1461 w a c + cell1461 (w+a) b c := by
  simp only [cell1461,change778,← add_assoc]
  ring

theorem flip1462 (w a b : ℝ) : cell1461 w a b = cell1461 w b a := by
  simp only [cell1461,change778,show w+b+a = w+a+b by ring]
  ring

theorem packLeft1462 (U : Finset (Fin k)) (t y c : ℝ)
    (hy : 0 ≤ y) (ht : c ≤ t) (hc : ∀ i ∈ U, s.b i ≤ c) :
    ∑ i ∈ U, cell1461 (t-s.b i) (s.m i) y ≤
      cell1461 (t-c) (∑ i ∈ U, s.m i) y := by
  induction U using Finset.induction_on_max generalizing c with
  | empty => simp [cell1461,change778]
  | insert i U hi ih =>
    have hn : i ∉ U := fun h => (hi i h).false
    have hb := hc i (mem_insert_self _ _)
    have ha := (s.width i).le.trans hb
    have hr := ih (s.a i) (ha.trans ht) (fun j hj => order784 s (hi j hj))
    have hw : 0 ≤ s.m i := (sub_pos.mpr (s.width i)).le
    rw [sum_insert hn,sum_insert hn,split1462]
    refine add_le_add (mono1461 hw hy (sub_nonneg.mpr ht) (sub_nonneg.mpr (hb.trans ht))
      (sub_le_sub_left hb _)) (hr.trans ?_)
    exact mono1461 (mass1462 s U) hy (add_nonneg (sub_nonneg.mpr ht) hw)
      (sub_nonneg.mpr (ha.trans ht)) (by unfold Spacing.Data.m; linarith only [hb])

theorem packRight1462 (U : Finset (Fin k)) (t y c : ℝ)
    (hy : 0 ≤ y) (ht : t ≤ c) (hc : ∀ i ∈ U, c ≤ s.a i) :
    ∑ i ∈ U, cell1461 (s.a i-t) y (s.m i) ≤
      cell1461 (c-t) y (∑ i ∈ U, s.m i) := by
  induction U using Finset.induction_on_min generalizing c with
  | empty => simp [cell1461,change778]
  | insert i U hi ih =>
    have hn : i ∉ U := fun h => (hi i h).false
    have ha := hc i (mem_insert_self _ _)
    have hb := ha.trans (s.width i).le
    have hr := ih (s.b i) (ht.trans hb) (fun j hj => order784 s (hi j hj))
    have hw : 0 ≤ s.m i := (sub_pos.mpr (s.width i)).le
    rw [sum_insert hn,sum_insert hn,flip1462 (c-t),split1462,flip1462 (c-t),
      flip1462 (c-t+s.m i)]
    refine add_le_add (mono1461 hy hw (sub_nonneg.mpr ht) (sub_nonneg.mpr (ht.trans ha))
      (sub_le_sub_right ha _)) (hr.trans ?_)
    exact mono1461 hy (mass1462 s U) (add_nonneg (sub_nonneg.mpr ht) hw)
      (sub_nonneg.mpr (ht.trans hb)) (by unfold Spacing.Data.m; linarith only [ha])

theorem rect1462 (U V : Finset (Fin k)) (c : ℝ)
    (hu : ∀ i ∈ U, s.b i ≤ c) (hv : ∀ j ∈ V, c ≤ s.a j) :
    (∑ i ∈ U, ∑ j ∈ V, cell1461 (s.a j-s.b i) (s.m i) (s.m j)) ≤
      cell1461 0 (∑ i ∈ U, s.m i) (∑ j ∈ V, s.m j) := by
  rw [sum_comm]
  refine (sum_le_sum fun j hj => packLeft1462 s U (s.a j) (s.m j) c
    (sub_pos.mpr (s.width j)).le (hv j hj) hu).trans ?_
  simpa only [sub_self] using packRight1462 s V c _ c (mass1462 s U) le_rfl hv


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mass1462
#print axioms Erdos366.Skeleton.Neutral.split1462
#print axioms Erdos366.Skeleton.Neutral.flip1462
#print axioms Erdos366.Skeleton.Neutral.packLeft1462
#print axioms Erdos366.Skeleton.Neutral.packRight1462
#print axioms Erdos366.Skeleton.Neutral.rect1462
