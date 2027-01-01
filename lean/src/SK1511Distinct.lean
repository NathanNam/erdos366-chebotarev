import SK1502End
import DE12Path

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


open Erdos366.Phases Erdos366.RegisterGate

theorem nodupShift1511 {β E : Type} [Field E] [NumberField E] {G H : ℕ} (t : Fin H → ℝ)
    (gap : ∀ i j, i < j → t i + 4*(G:ℝ) < t j) (R : List (Erdos366.Phases.Raw H β E))
    (hd : R.Nodup) (hl : ∀ r ∈ R, Erdos366.Phases.Local G r.2) :
    (R.map (Erdos366.Phases.shift t)).Nodup := by
  have apart (a b : Raw H β E) (ha : Erdos366.Phases.Local G a.2)
      (hb : Erdos366.Phases.Local G b.2) (lt : a.1 < b.1) :
      shift t a ≠ shift t b := by
    intro eq
    have h : Real.log (shift t a).hi + 3*(G:ℝ) < Real.log (shift t b).lo := by
      rw [shift_hi,shift_lo]
      exact output_gap gap lt ha.2 hb.1
    rw [eq] at h
    exact (not_lt_of_ge ((Real.log_le_log (shift t b).pos (shift t b).order).trans
      (le_add_of_nonneg_right (by positivity)))) h
  have inj (a b : Raw H β E) (ha : Erdos366.Phases.Local G a.2)
      (hb : Erdos366.Phases.Local G b.2) (eq : shift t a = shift t b) : a = b := by
    have hi : a.1 = b.1 := le_antisymm
      (le_of_not_gt fun h => apart b a hb ha h eq.symm)
      (le_of_not_gt fun h => apart a b ha hb h eq)
    obtain ⟨i,la,ga,xa,ya,za,pa,oa,fa⟩ := a
    obtain ⟨j,lb,gb,xb,yb,zb,pb,ob,fb⟩ := b
    change i = j at hi
    subst j
    have el : la = lb := congrArg Entry.leaf eq
    have eg : ga = gb := congrArg Entry.aut eq
    have ex : xa = xb := mul_left_cancel₀ (Real.exp_pos (t i)).ne' (congrArg Entry.lo eq)
    have ey : ya = yb := mul_left_cancel₀ (Real.exp_pos (t i)).ne' (congrArg Entry.hi eq)
    have ez : za = zb := congrArg Entry.height eq
    subst lb gb xb yb zb
    rfl
  induction R with
  | nil => simp
  | cons a R ih =>
    obtain ⟨hna,hn⟩ := List.nodup_cons.mp hd
    rw [List.map_cons,List.nodup_cons]
    have tail : ∀ r ∈ R, Erdos366.Phases.Local G r.2 :=
      fun r hr => hl r (List.mem_cons_of_mem _ hr)
    refine ⟨?_,ih hn tail⟩
    intro hm
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp hm
    exact hna ((inj b a (tail b hb) (hl a List.mem_cons_self) eq) ▸ hb)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.nodupShift1511
