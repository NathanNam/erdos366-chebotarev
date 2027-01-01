import SK1501Mix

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

open Erdos366.LinearGate
attribute [local instance] additive1501 scalar1501
variable (p : Plan d G) {J : Type} [Fintype J] 
  (e : Fin p.A × Alphabet d ≃ Alphabet d × J) (g : J → J → 𝓞 E)
  (pr : Finset Nat.Primes) (l : ℕ) (u : Alphabet d × J → ℝ) (i : Alphabet d)
  {δ : 𝓞 E} (C : Fin (batch G) → Extension (batch G) δ →ₗ[𝓞 E] 𝓞 E)
  (z : points1499 d p e i → J → Extension (batch G) δ)
  (h : ∀ j b w, C b (z w j) = (atom1499 d p e i j).value b (w j))


open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate

variable [Nonempty J] {β X : Type} [Fintype β] [Fintype X] [Nonempty X]
  {tag : β → Sector} {A : Env X} {I : Sector} {t : Tree β Unit}
  {ds : J → Erdos366.TwoCuts.Leaves E G tag A}
  {j : points1499 d p e i → X} {b : Family (points1499 d p e i)}

include h in
omit [IsGalois ℚ E] in
theorem codedGroup1501 (sys : WindowPrice.System E) {D : ℕ} (c : β → ℝ)
    (R : J → List (Entry β E)) (order : List J)
    (hd : depth t ≤ D)
    (hj : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector t))
    (all : ∀ a, a ∈ order) (size : order.length = Fintype.card J)
    (ht : ∀ a, ∀ w ∈ R a, w.height = marker G)
    (hroot : rootSector t = p.out)
    (build : Formed ds δ I t (small1499 d p e i) j b z)
    (free : Independent ds)
    (pos : ∀ a, 0 < c a) (width : Widths G R [] c (pad G))
    (off : Offers t (small1499 d p e i) b z (bkg1500 d p e i))
    (marks : tests ((Erdos366.TwoCuts.plan ds (side_of_formed build).1 pos width).marks order)
      = requests1501 d p e i)
    (cap : ∑ a, capacity (batch G) tag (pad G) (R a) = marks1500 d p e i) :
    coded1495 sys D (observe (.mk ds (small1499 d p e i) j b z build free) order
      (channel1501 g pr l C) (scheduleTop1501 d u i) Finset.univ.toList c R)
      (raw1500 d p e g sys pr l u i) := by
  refine ⟨hd,hj,all,size,ht,I,build,pos,width,_,off,?_⟩
  rw [hroot]
  refine ⟨coding1501 d p e g pr l i C z h,?_⟩
  rw [marks,cap]
  have hn : normalizer (XZ d p) = (Fintype.card J:ℝ) * batch G * p.out.mass :=
    congrArg (fun k : ℕ => (k:ℝ) * batch G * p.out.mass) (equalSize1500 d p e)
  have hc : sys.C.cost (bkg1500 d p e i + signals1500 d p e g pr l u i) =
      sys.C.cost (bkg1500 d p e i +
        (tapList (coding1501 d p e g pr l i C z h) (scheduleTop1501 d u i)
          Finset.univ.toList + requests1501 d p e i)) := by
    apply sys.C_transfer.cost_congr
    intro L₀
    rw [Test.read_add,Test.read_add,allRead1501 d p e g pr l u i C z h L₀]
  unfold raw1500 Erdos366.BillIdentity.netCost
  rw [hc,hn]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.codedGroup1501
