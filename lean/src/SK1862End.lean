import SK1861End
import SK1508End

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


open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Erdos366.PacketFamily
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000

open Erdos366.SourceCost Erdos366.PacketCosts Erdos366.RunFactors
open Erdos366.RingGate Erdos366.ShadowField Erdos366.RawPacket Erdos366.ImageGate
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts


open Erdos366.UniformStep Erdos366.MarkerFee Erdos366.BillIdentity
open scoped BigOperators NumberField

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tree : Tree L Unit}
  


open Module Erdos366.LinearGate Erdos366.ReturnGate Erdos366.RestoreGate
open Erdos366.ShadowHeight Erdos366.WidthRange Erdos366.ShadowProduct
open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate OAI.NumberTheory.Beal.Profile


open Erdos366.Phases Erdos366.GroupOrder Erdos366.Paths Erdos366.SingleRuns

variable {J : Type} {k e : ℕ}
  (B : Board L E G k e) (s : J → Signs G k) (j : Picks G)
  (F : Update1843 G δ tag I tree) (m : Factors1856 B)
  (start : J → Frame G δ Unit tag I tree) (a : Fin G)
  (t : Fin (lengthOf B) → ℝ)

def atFrame1862 (n : ℕ) (i : J) := fromFrame1505 (frames1857 B (s i) F m (start i) n)

def intermediate1862 (r : ℕ) (i : J) :=
  fromFrame1505 (inside1857 B (s i) F m (frames1857 B (s i) F m (start i) a.val) a r)

omit [IsGalois ℚ E] in
theorem lastFrame1862 {σ : Fin (k+1)} (i : J) (same : s i a = σ) :
    intermediate1862 B s F m start a (count B σ + 1) i =
      atFrame1862 B s F m start (a.val+1) i := by
  subst σ
  unfold intermediate1862 atFrame1862
  rw [boundary1857]

omit [IsGalois ℚ E] in
theorem pathUpdate1862 {σ : Fin (k+1)} (i : J) (same : s i a = σ)
    (z : Steps B σ) :
    toFrame1505 (intermediate1862 B s F m start a (z.val+1) i) =
      F (m a σ z) (toFrame1505 (intermediate1862 B s F m start a z.val i)) := by
  subst σ
  simp only [intermediate1862,unpack1505]
  exact update_at1857 B (s i) F m _ a z

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.atFrame1862
#print axioms Erdos366.Skeleton.Neutral.intermediate1862
#print axioms Erdos366.Skeleton.Neutral.lastFrame1862
#print axioms Erdos366.Skeleton.Neutral.pathUpdate1862
