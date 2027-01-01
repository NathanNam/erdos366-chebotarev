import DE12Path
import SK141Model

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


open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts


open Erdos366.SourceCost Erdos366.UniformStep

open Erdos366.PacketCosts
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7200
open scoped Classical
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

open Module Erdos366.LinearGate Erdos366.DigitPrice Erdos366.ReturnGate
open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.ShadowHeight
open Erdos366.WidthRange Erdos366.RawPacket Erdos366.RingGate
set_option maxHeartbeats 730000
set_option maxRecDepth 11500
open Erdos366.RawPacket Erdos366.ShadowField Erdos366.ShadowProduct
open Erdos366.RingGate Erdos366.ImageGate

open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate Erdos366.BillIdentity
open Erdos366.PacketFamily

open Erdos366.MarkerFee

open OAI.NumberTheory.Beal.Profile
open Erdos366.FreshGate (raw)
open scoped NumberField


open Erdos366.Phases Erdos366.GroupOrder
open Erdos366.RunFactors (Closing Singles Frame Sized Added Slot observe)
open Erdos366.SingleRuns
open Erdos366.RunFactors (Layout)
open Erdos366.Paths

variable {β : Type} {k e : ℕ}
variable (B : Board β E G k e) (s : Signs G k)
variable [Fintype β] {K : Type} [Fintype K] [Nonempty K]
  {δ : 𝓞 E} {tag : β → Sector} {I : Sector} {tree : Tree β Unit}
variable (F : Update G δ K tag I tree) (m : Factors B)
  (start : Frame G δ K tag I tree) (a : Fin G)
variable {C V : ℝ} {c : β → ℝ} {n u : ℕ} {P : Supply B}
  {t : Fin (lengthOf B) → ℝ}

omit [IsGalois ℚ E] in
theorem sizeWalk1508 (j : Picks G) (valid : ∀ w q, Added w q (F w q))
    (H : Conditions B t C V n tag tree c) (M : Rates B P t m)
    (init : Sized V start) (lim : heightAt V (G * stride B) ≤ C*(G:ℝ)^u)
    (r : ℕ) (hr : r ≤ count B (s a) + 1) :
    Sized (C*(G:ℝ)^u) (inside B s F m (frames B s F m start a.val) a r) := by
  have pre := frames_size B s F m start j valid H M init a.val a.isLt.le
  have sz := interior_size B s F m _ a j valid H M pre r hr
  have total : clock B s a.val + r ≤ G * stride B := calc
    _ ≤ clock B s (a.val+1) := by rw [time_next]; exact Nat.add_le_add_left hr _
    _ ≤ clock B s G := time_mono B s a.isLt
    _ ≤ _ := time_limit B s G
  apply Erdos366.RunFactors.enlarge_size sz
  apply le_trans _ lim
  exact mul_le_mul_of_nonneg_left (add_le_add_left (Nat.cast_le.mpr total) _)
    (by linarith only [H.v1])

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sizeWalk1508
