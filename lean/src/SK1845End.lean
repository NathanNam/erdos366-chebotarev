import SK1844End
import SK1842End
import SK1818End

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
open Erdos366.RunFactors Erdos366.DigitPrice Erdos366.BatchGate Erdos366.SplitDigits
open Erdos366.DigitLifts Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.UniformStep
open scoped NumberField
omit [IsGalois ℚ E]
variable {p : ℕ} {δ : 𝓞 E} {tag : L → Sector} {t : Tree L Unit}
  {I : Sector}

def At1845 (p : ℕ) (R : List (Entry L E)) (m : L → Section1817 E)
    (q : Frame G δ Unit tag I t) : Prop :=
  ∃ v : FinPlace E, v.resPrime.val = p ∧
    ∃ sp : Split E v.resPrime.val, Placed G v.resPrime.val R ∧
      (∀ l, ready1817 sp (over v) (used R l) (m l)) ∧ Cleared1837 m R v q

theorem at_safe1845 {R : List (Entry L E)} {m : L → Section1817 E}
    {q : Frame G δ Unit tag I t} (h : At1845 p R m q) : Safe1842 m q := by
  obtain ⟨v,_,sp,_,gen,clear⟩ := h
  exact safe1842 sp gen clear

theorem at_of1845 [Fact p.Prime] {R : List (Entry L E)} {m : L → Section1817 E}
    (q : Frame G δ Unit tag I t) (sp : Split E p) (w : PPlace E p)
    (pl : Placed G p R) (gen : ∀ l, ready1817 sp w (used R l) (m l))
    (clear : ∀ l, clear1817 sp w (used R l) (m l) ((fromFrame1505 q).leaf.L l)) :
    At1845 p R m q := by
  rcases w with ⟨v,rfl⟩
  refine ⟨v,rfl,sp,pl,gen,?_⟩
  cases q with
  | mk ds _ _ _ _ _ _ =>
    change ∀ sp' : Split E v.resPrime.val, ∀ a l,
      clear1817 sp' (over v) (used R l) (m l) ((ds a).L l)
    rintro sp' ⟨⟩ l
    exact clear l

theorem single1845 [Fact p.Prime] (sp : Split E p) (v : PPlace E p)
    (q : Frame G δ Unit tag I t) (r : Entry L E) {m : Section1817 E}
    (gen : ready1817 sp v {r.aut} m)
    (clear : clear1817 sp v {r.aut} m ((fromFrame1505 q).leaf.L r.leaf))
    (low : width r ≤ Real.log p) (high : Real.log p ≤ width r + grain G) :
    At1845 p [r] (at1844 r.leaf m) q := by
  obtain ⟨pl,ok⟩ := read_single1844 sp v r gen low high
  refine at_of1845 q sp v pl ok ?_
  intro l
  rw [used_single,at1844]
  by_cases h : l = r.leaf
  · subst l
    simpa only [ite_true] using clear
  · simpa only [ite_eq_right h] using empty_clear1844 sp v ((fromFrame1505 q).leaf.L l)

theorem conventional1845 [Fact p.Prime] {R : List (Entry L E)} {m : L → Multiplier E}
    {V : ℝ} (slot : Erdos366.RunFactors.Slot G V p R m) (q : Frame G δ Unit tag I t) :
    At1845 p R (fun l => ordinary1818 (m l)) q := by
  obtain ⟨sp,pl,_,_,v,gen⟩ := slot
  exact at_of1845 q sp v pl
    (fun l => (usual1818 sp v _ _ (gen l)).1)
    (fun l => (usual1818 sp v _ _ (gen l)).2 _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.At1845
#print axioms Erdos366.Skeleton.Neutral.at_safe1845
#print axioms Erdos366.Skeleton.Neutral.at_of1845
#print axioms Erdos366.Skeleton.Neutral.single1845
#print axioms Erdos366.Skeleton.Neutral.conventional1845
