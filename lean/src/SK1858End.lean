import SK1857End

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


open Filter Real NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.RunFactors (Closing Singles Slot Frame)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns
open Erdos366.QuotientTerm Erdos366.DigitPrice Erdos366.DigitLifts
open scoped NumberField
variable {k e : ℕ} (B : Board L E G k e)

open Erdos366.Paths
omit [IsGalois ℚ E]
variable (s : Signs G k)
  {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tree : Tree L Unit}
variable (F : Update1843 G δ tag I tree) (m : Factors1856 B)
  (start : Frame G δ Unit tag I tree) (a : Fin G)

variable {P₀ : Supply1856 B} {t : Fin (lengthOf B) → ℝ}
open Erdos366.MarkerGate

theorem common1858 (H : Rates1856 B P₀ t m) (j : Fin (G^2)) (d : Steps B (s a)) :
    ∃ v : FinPlace E, v.resPrime.val = prime B (s a) (P₀.p (s a)) (P₀.q (s a)) d ∧
      (∃ sp : Split E v.resPrime.val,
        Erdos366.UniformStep.Placed G v.resPrime.val (translated B (s a) a j t d) ∧
        ∀ i, ready1817 sp (over v) (used (translated B (s a) a j t d) i) (m a (s a) d i)) ∧
      ∀ {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tree : Tree L Unit}
        (F : Update1843 G δ tag I tree), (∀ b p, Safe1842 b p → Added1837 b p (F b p)) →
        ∀ start : Frame G δ Unit tag I tree,
          let Q := inside1857 B s F m start a
          Cleared1837 (m a (s a) d) (translated B (s a) a j t d) v (Q d.val) ∧
          Added1837 (m a (s a) d) (Q d.val) (Q (d.val+1)) := by
  obtain ⟨v,hv,w,step⟩ := ((H a (s a)).1 j d).1
  refine ⟨v,hv,w,?_⟩
  intro δ tag I tree F valid start
  exact step F valid _ (update_at1857 B s F m start a)

theorem actual1858 (valid : ∀ b p, Safe1842 b p → Added1837 b p (F b p))
    (H : Rates1856 B P₀ t m) (j : Fin (G^2)) (d : Steps B (s a)) :
    let Q := inside1857 B s F m start a
    At1845 (prime B (s a) (P₀.p (s a)) (P₀.q (s a)) d)
      (translated B (s a) a j t d) (m a (s a) d) (Q d.val) ∧
    Added1837 (m a (s a) d) (Q d.val) (Q (d.val+1)) := by
  intro Q
  obtain ⟨v,hv,⟨sp,hp,gen⟩,ok⟩ := common1858 B s m a H j d
  obtain ⟨clear,change⟩ := ok F valid start
  exact ⟨⟨v,hv,sp,hp,gen,clear⟩,change⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.common1858
#print axioms Erdos366.Skeleton.Neutral.actual1858
