import SK1764End
import SK1552End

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

def uniformFrame1765 (p : Frame G δ Unit tag I t) : Prop :=
  uniform1764 (fromFrame1505 p).back

omit [IsGalois ℚ E] in
theorem renew1765 (ck : Control E K) (hg : 4 ≤ log G) (ht : Ordered I t) (lab : labels tag t)
    {m : L → Multiplier E} {p q : Frame G δ Unit tag I t} (h : Added m p q) :
    ∃ q', Added m p q' ∧ sharpFrame1552 K q' ∧ uniformFrame1765 q' := by
  cases h with
  | mk ds left old ns _right new ch =>
    obtain ⟨Y,fy,ny,B,j,b,out,hf,hc,hu⟩ := build1764 (ns ()) δ ck hg ht lab
    refine ⟨_,Added.mk ds left old ns (z := fun y _ => out y) hf new ch,hc,?_⟩
    unfold uniformFrame1765
    dsimp only [fromFrame1505]
    have transfer {X Y : Type} {fx fx' : Fintype X} {fy fy' : Fintype Y} {j : Y → X}
        (h : @uniform1764 X Y fx fy j) : @uniform1764 X Y fx' fy' j := by
      cases Subsingleton.elim fx fx'
      cases Subsingleton.elim fy fy'
      exact h
    exact transfer hu

omit [IsGalois ℚ E] in
theorem update1765 (ck : Control E K) (hg : 4 ≤ log G) (ht : Ordered I t) (lab : labels tag t)
    (F : Update G δ Unit tag I t) (ok : ∀ b p, Added b p (F b p)) :
    ∃ F' : Update G δ Unit tag I t, (∀ b p, Added b p (F' b p)) ∧
      (∀ b p, sharpFrame1552 K (F' b p)) ∧ ∀ b p, uniformFrame1765 (F' b p) := by
  choose f h k using fun b p => renew1765 ck hg ht lab (ok b p)
  exact ⟨f,h,fun b p => (k b p).1,fun b p => (k b p).2⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.uniformFrame1765
#print axioms Erdos366.Skeleton.Neutral.renew1765
#print axioms Erdos366.Skeleton.Neutral.update1765
