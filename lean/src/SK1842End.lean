import SK1837End
import SK1782Renew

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


open Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange
open Erdos366.ShadowField Erdos366.PacketFamily Erdos366.RawPacket
open Erdos366.SourceCost Erdos366.RunFactors Erdos366.Paths
open Erdos366.RingGate Erdos366.DigitPrice
open Real Module

variable {δ : 𝓞 E} {tag : L → Sector} {t : Tree L Unit}
  {I : Sector} {K : ℝ}
open Erdos366.SplitDigits Erdos366.BatchGate Erdos366.RegisterGate Erdos366.MarkerGate


def Safe1842 (m : L → Section1817 E) (p : Frame G δ Unit tag I t) : Prop :=
  ∀ l, Function.Injective (combine1817 (m l) ((fromFrame1505 p).leaf.L l))

omit [IsGalois ℚ E] in
theorem safe1842 {m : L → Section1817 E} {p : Frame G δ Unit tag I t}
    {v : FinPlace E} {R : List (Entry L E)} (sp : Split E v.resPrime.val)
    (gen : ∀ l, ready1817 sp (over v) (used R l) (m l))
    (clear : Cleared1837 m R v p) : Safe1842 m p := by
  cases p with
  | mk ds B j b y left old =>
    change ∀ l, Function.Injective (combine1817 (m l) ((ds ()).L l))
    change ∀ sp : Split E v.resPrime.val, ∀ a l,
      clear1817 sp (over v) (used R l) (m l) ((ds a).L l) at clear
    exact fun l => inject1817 sp (over v) _ _ (gen l) _ (clear sp () l)

omit [IsGalois ℚ E] in
theorem renew1842 {v : FinPlace E} (Z : ScaledModel v 0)
    (ck : Control E K) (hg : 4 ≤ log G) (ht : Ordered I t) (lab : labels tag t)
    {m : L → Section1817 E} {p : Frame G δ Unit tag I t} (h : Safe1842 m p) :
    ∃ q, Added1837 m p q ∧ sharpFrame1552 K q ∧ uniformFrame1765 q ∧ layoutFrame1782 q := by
  cases p with
  | mk ds B₀ j₀ b₀ y left old =>
    obtain ⟨ns,ch⟩ := make_change1833 Z ds m
    have inj : ∀ a l, Function.Injective (combine1817 (m l) ((ds a).L l)) := by
      rintro ⟨⟩ l
      exact h l
    have new := change_product1833 Z ch inj old
    obtain ⟨Y,fy,ny,B,j,b,out,hf,hc,hu,hl⟩ := build1778 (ns ()) δ ck hg ht lab
    refine ⟨_,Added1837.mk ds left old ns (z := fun y _ => out y) hf new ch,hc,?_,?_⟩
    · unfold uniformFrame1765
      dsimp only [fromFrame1505]
      have transfer {X Y : Type} {fx fx' : Fintype X} {fy fy' : Fintype Y} {j : Y → X}
          (h : @uniform1764 X Y fx fy j) : @uniform1764 X Y fx' fy' j := by
        cases Subsingleton.elim fx fx'
        cases Subsingleton.elim fy fy'
        exact h
      exact transfer hu
    · unfold layoutFrame1782
      dsimp only [fromFrame1505]
      convert hl using 1

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Safe1842
#print axioms Erdos366.Skeleton.Neutral.safe1842
#print axioms Erdos366.Skeleton.Neutral.renew1842
