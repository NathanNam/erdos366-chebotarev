import SK1871End
import SK1547History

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


open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.DigitLifts
open Erdos366.RunFactors (Added Frame Slot)
open Erdos366.SplitDigits Erdos366.DigitPrice
open Erdos366.Phases Erdos366.GroupOrder
open scoped BigOperators NumberField
set_option maxHeartbeats 7200000
set_option maxRecDepth 18000

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tr : Tree L Unit}
    {k u : ℕ}
open Erdos366.UniformStep (width grain pieces)
omit [IsGalois ℚ E]

theorem logSlot1874 {R : List (Entry L E)} {m : L → Section1817 E}
    {p : ℕ} {f : Frame G δ Unit tag I tr} (slot : At1845 p R m f) (i : L) :
    Real.log (Fintype.card (m i).A) ≤ (R.map (mark1547 i)).sum + toll1547 E G := by
  obtain ⟨v,rfl,sp,pl,gen,_⟩ := slot
  let p := v.resPrime.val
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
  rw [card1817 sp (over v) _ _ (gen i)]
  have fe : Finset.univ.filter (fun g => g ∈ used R i) = used R i := by ext; simp
  simpa only [← Finset.sum_filter,fe,Finset.sum_add_distrib,pieces1547,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,toll1547] using v₀

theorem history1874 (B : Board L E G k u) (s : Signs G k) (j : Picks G)
    {P₀ : Supply1856 B} {t : Fin (lengthOf B) → ℝ} (F : Update1843 G δ tag I tr)
    (M : Factors1856 B) (valid : ∀ m q, Safe1842 m q → Added1837 m q (F m q)) (rates : Rates1856 B P₀ t M)
    (f : Frame G δ Unit tag I tr) (i : L) (N : ℕ) (hn : N ≤ G) :
    bits1547 (frames1857 B s F M f N) i ≤ bits1547 f i +
      (((initial B s j N).map (Erdos366.Phases.shift t)).map (mark1547 i)).sum +
      (clock B s N:ℝ) * toll1547 E G := by
  induction N with
  | zero => simp [frames1857,Erdos366.Paths.initial,clock]
  | succ N ih =>
    let a : Fin G := ⟨N,hn⟩
    let old := frames1857 B s F M f a.val
    let prev := initial B s j a.val
    have inside_bound (n : ℕ) (h : n ≤ Erdos366.SingleRuns.count B (s a)+1) :
        bits1547 (inside1857 B s F M old a n) i ≤ bits1547 f i +
          (((grow (addition B (s a) a (j a)) prev n).map (Erdos366.Phases.shift t)).map
            (mark1547 i)).sum + ((clock B s a.val:ℝ) + n) * toll1547 E G := by
      induction n with
      | zero =>
        rw [Nat.cast_zero,add_zero]
        exact ih (Nat.le_of_succ_le hn)
      | succ n ii =>
        let z : Steps B (s a) := ⟨n,h⟩
        have act := actual1858 B s F M old a valid rates (j a) z
        have step : bits1547 (inside1857 B s F M old a (n+1)) i ≤
            bits1547 (inside1857 B s F M old a n) i +
              ((Erdos366.SingleRuns.translated B (s a) a (j a) t z).map (mark1547 i)).sum +
                toll1547 E G := by
          have delta := delta1871 i act.1 act.2
          exact delta.le.trans ((add_le_add le_rfl (logSlot1874 act.1 i)).trans_eq (add_assoc _ _ _).symm)
        have v := ii (Nat.le_of_succ_le h)
        rw [
          show grow (addition B (s a) a (j a)) prev (n+1) = _ from
            grow_next (addition B (s a) a (j a)) prev z,
          List.map_append,List.map_append,List.sum_append,Nat.cast_succ]
        unfold Erdos366.SingleRuns.translated at step
        linarith only [v,step]
    change bits1547 (frames1857 B s F M f (a.val+1)) i ≤ bits1547 f i +
      (((initial B s j (a.val+1)).map (Erdos366.Phases.shift t)).map (mark1547 i)).sum +
      (clock B s (a.val+1):ℝ) * toll1547 E G
    rw [boundary1857,Erdos366.Paths.install,time_next,Nat.cast_add]
    exact inside_bound _ le_rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.logSlot1874
#print axioms Erdos366.Skeleton.Neutral.history1874
