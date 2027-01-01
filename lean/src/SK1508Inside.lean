import SK1505Wrap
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
  (F : Update G δ Unit tag I tree) (m : Factors B)
  (start : J → Frame G δ Unit tag I tree) (a : Fin G)
  (t : Fin (lengthOf B) → ℝ)

def atFrame1508 (n : ℕ) (i : J) := fromFrame1505 (frames B (s i) F m (start i) n)

def atList1508 (n : ℕ) (i : J) :=
  (initial B (s i) j n).map (Erdos366.Phases.shift t)

def intermediate1508 (r : ℕ) (i : J) :=
  fromFrame1505 (inside B (s i) F m (frames B (s i) F m (start i) a.val) a r)

def partialList1508 (r : ℕ) (i : J) :=
  lists B (s i a) a (j a) t (fun _ : Unit => initial B (s i) j a.val) r ()

def clip1508 (σ : Fin (k+1)) (r : ℕ) : Steps B σ := ⟨min r (count B σ),by omega⟩

omit [IsGalois ℚ E] in
theorem pathOne1508 (valid : ∀ u q, Added u q (F u q))
    {σ : Fin (k+1)} (i : J) (same : s i a = σ) (r : ℕ) (hr : r < count B σ + 1) :
    Added (m a σ (clip1508 B σ r))
      (toFrame1505 (intermediate1508 B s F m start a r i))
      (toFrame1505 (intermediate1508 B s F m start a (r+1) i)) := by
  subst σ
  let z : Steps B (s i a) := ⟨r,hr⟩
  have h : clip1508 B (s i a) r = z := Fin.ext (min_eq_left (by omega))
  simp only [intermediate1508,unpack1505,h]
  let old := frames B (s i) F m (start i) a.val
  rw [show inside B (s i) F m old a (r+1) = _ from update_at B (s i) F m old a z]
  exact valid _ _

omit [IsGalois ℚ E] [Fintype L] in
theorem addOne1508 {σ : Fin (k+1)} (i : J) (same : s i a = σ)
    (r : ℕ) (hr : r < count B σ + 1) :
    partialList1508 B s j a t (r+1) i = partialList1508 B s j a t r i ++
      Erdos366.SingleRuns.translated B σ a (j a) t (clip1508 B σ r) := by
  subst σ
  let z : Steps B (s i a) := ⟨r,hr⟩
  rw [show clip1508 B (s i a) r = z from Fin.ext (min_eq_left (by omega))]
  exact congrFun (append_rule B (s i a) a (j a) t (fun _ : Unit => initial B (s i) j a.val) z) ()

omit [IsGalois ℚ E] in
theorem lastFrame1508 {σ : Fin (k+1)} (i : J) (same : s i a = σ) :
    intermediate1508 B s F m start a (count B σ + 1) i =
      atFrame1508 B s F m start (a.val+1) i := by
  subst σ
  unfold intermediate1508 atFrame1508
  rw [Erdos366.Paths.boundary]

omit [IsGalois ℚ E] [Fintype L] in
theorem lastList1508 {σ : Fin (k+1)} (i : J) (same : s i a = σ) :
    partialList1508 B s j a t (count B σ + 1) i =
      atList1508 B s j t (a.val+1) i := by
  subst σ
  unfold partialList1508 atList1508
  rw [Erdos366.Paths.install]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.atFrame1508
#print axioms Erdos366.Skeleton.Neutral.atList1508
#print axioms Erdos366.Skeleton.Neutral.intermediate1508
#print axioms Erdos366.Skeleton.Neutral.partialList1508
#print axioms Erdos366.Skeleton.Neutral.clip1508
#print axioms Erdos366.Skeleton.Neutral.pathOne1508
#print axioms Erdos366.Skeleton.Neutral.addOne1508
#print axioms Erdos366.Skeleton.Neutral.lastFrame1508
#print axioms Erdos366.Skeleton.Neutral.lastList1508
