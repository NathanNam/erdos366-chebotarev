import SK1530Run
import SK268Size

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


open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.DigitLifts
open Erdos366.RunFactors Erdos366.SplitDigits Erdos366.DigitPrice
open Erdos366.UniformStep (width grain pieces)
open scoped BigOperators NumberField
set_option maxHeartbeats 7200000
set_option maxRecDepth 15000

def mark1547 (i : L) (r : Entry L E) := if r.leaf = i then width r else 0
def toll1547 (E : Type) [Field E] [NumberField E] (G : ℕ) :=
  (Fintype.card Gal(E/ℚ):ℝ) * grain G

omit [IsGalois ℚ E] [Fintype L] in
theorem pieces1547 (i : L) (R : List (Entry L E)) :
    (∑ g : Gal(E/ℚ), ((pieces R i g).map width).sum) = (R.map (mark1547 i)).sum := by
  induction R with
  | nil => simp [pieces]
  | cons r R ih =>
    have step (g : Gal(E/ℚ)) :
        ((pieces (r::R) i g).map width).sum =
          (if r.aut = g then mark1547 i r else 0) + ((pieces R i g).map width).sum := by
      by_cases h : r.leaf = i <;> by_cases e : r.aut = g <;> simp [pieces,mark1547,h,e]
    simp only [step,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
      ih,List.map_cons,List.sum_cons]

omit [IsGalois ℚ E] [Fintype L] in
theorem logSlot1547 {R : List (Entry L E)} {m : L → Multiplier E}
    {V : ℝ} {p : ℕ} (slot : Slot G V p R m) (i : L) :
    Real.log (Fintype.card (Residue (m i))) ≤ (R.map (mark1547 i)).sum + toll1547 E G := by
  obtain ⟨sp,pl,_,_,v,gen⟩ := slot
  have one (g : Gal(E/ℚ)) : (if g ∈ used R i then Real.log p else 0) ≤
      ((pieces R i g).map width).sum + grain G := by
    have hG : 0 < grain G := Real.exp_pos _
    split
    next h =>
      rcases pl i g h with ⟨a,Y,eq,fit⟩|⟨r,hr,_,hp⟩
      · rw [← (eq.map width).sum_eq,Erdos366.UniformStep.fits_total fit]
        linarith only [hG]
      · simpa only [hr,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using hp
    next h =>
      have empty : pieces R i g = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro r hr
        obtain ⟨hh,hl,ha⟩ := Erdos366.UniformStep.piece_mem.mp hr
        exact h (Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hh,hl⟩,ha⟩)
      simpa only [empty,List.map_nil,List.sum_nil,zero_add] using hG.le
  have v₀ := Finset.sum_le_sum (s:=Finset.univ) fun g _ => one g
  rw [Erdos366.SplitDigits.size sp (gen i),Nat.cast_pow,Real.log_pow]
  have fe : Finset.univ.filter (fun g => g ∈ used R i) = used R i := by ext; simp
  simpa only [← Finset.sum_filter,fe,Finset.sum_add_distrib,pieces1547,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,toll1547] using v₀

omit [IsGalois ℚ E] [Fintype L] in
theorem labels1547 (s : ℝ) (hs : 0 < s) (U : Labels E L) (i : L) :
    ((list1502 G s hs U).map (mark1547 i)).sum = nominal268 U i := by
  rw [list1502,List.map_map,Finset.sum_map_toList,nominal268]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Function.comp_apply,entry1502,mark1547,width,Calibration.logSize,mul_div_mul_left _ _ hs.ne']

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mark1547
#print axioms Erdos366.Skeleton.Neutral.toll1547
#print axioms Erdos366.Skeleton.Neutral.pieces1547
#print axioms Erdos366.Skeleton.Neutral.logSlot1547
#print axioms Erdos366.Skeleton.Neutral.labels1547
