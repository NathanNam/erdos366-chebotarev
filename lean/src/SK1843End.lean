import SK1842End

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


abbrev Update1843 (G : ℕ) (δ : 𝓞 E) (tag : L → Sector) (I : Sector) (t : Tree L Unit) :=
  (L → Section1817 E) → Frame G δ Unit tag I t → Frame G δ Unit tag I t

omit [IsGalois ℚ E] in
theorem update1843 {v : FinPlace E} (Z : ScaledModel v 0) (ck : Control E K)
    (hg : 4 ≤ log G) (ht : Ordered I t) (lab : labels tag t) :
    ∃ F : Update1843 G δ tag I t,
      (∀ b p, Safe1842 b p → Added1837 b p (F b p)) ∧
      (∀ b p, sharpFrame1552 K (F b p)) ∧
      (∀ b p, uniformFrame1765 (F b p)) ∧
      ∀ b p, layoutFrame1782 (F b p) := by
  have next (b : L → Section1817 E) (p : Frame G δ Unit tag I t) :
      ∃ q, (Safe1842 b p → Added1837 b p q) ∧ sharpFrame1552 K q ∧
        uniformFrame1765 q ∧ layoutFrame1782 q := by
    by_cases hb : Safe1842 b p
    · obtain ⟨q,u,v'⟩ := renew1842 Z ck hg ht lab hb
      exact ⟨q,fun _ => u,v'⟩
    cases p with
    | mk ds _ _ _ _ _ old =>
      obtain ⟨Y,fy,ny,B,j,f,out,hf,hc,hu,hl⟩ := build1778 (ds ()) δ ck hg ht lab
      refine ⟨Frame.mk ds B j f (fun y _ => out y) hf old,fun u => (hb u).elim,hc,?_,?_⟩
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
  choose F valid extra using next
  exact ⟨F,valid,fun b p => (extra b p).1,fun b p => (extra b p).2.1,
    fun b p => (extra b p).2.2⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Update1843
#print axioms Erdos366.Skeleton.Neutral.update1843
