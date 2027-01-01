import SK1505Wrap
import SK1504End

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

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {t : Tree L Unit}
  {J : Type} [Fintype J] [Nonempty J]

attribute [local instance] additive1501 scalar1501

variable (p : Plan d G) (arr : Fin p.A → Alphabet d → Cell1504 G δ tag I t)

def populated1505 : Plan d G :=
  { p with out := rootSector t, tag := tag, pkt := fun a c => piece1505 (arr a c) }

variable (e : Fin p.A × Alphabet d ≃ Alphabet d × J) (i : Alphabet d)

def slice1505 (j : J) := arr (e.symm (i,j)).1 (e.symm (i,j)).2

def assembled1505 : Frame G δ J tag I t :=
  let a := slice1505 d p arr e i
  .mk (leaf1504 a) (Env.pi (fun j => (a j).B)) (back1504 a)
    (productBody1504 (fun j => (a j).body)) (values1504 a) (manyForm1504 a) (leafFree1504 a)

omit [IsGalois ℚ E] in
theorem packetPrice1505 (g : J → J → 𝓞 E) (sys : WindowPrice.System E) (pr : Finset Nat.Primes)
    (l : ℕ) (u : Alphabet d × J → ℝ) {D : ℕ}
    (R : J → List (Entry L E)) (order : List J)
    (hd : depth t ≤ D)
    (hj : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector t))
    (ho : order.Perm Finset.univ.toList)
    (hr : ∀ j, (R j).Perm (entries1502 d (populated1505 d p arr) e i j)) :
    coded1495 sys D (Erdos366.RunFactors.observe (assembled1505 d p arr e i) order
      (channel1501 g pr l (coeff1501 (G:=G) δ)) (scheduleTop1501 d u i) Finset.univ.toList
      (share d) R) (raw1500 d (populated1505 d p arr) e g sys pr l u i) := by
  let a := slice1505 d p arr e i
  exact codedHistory1503 d (populated1505 d p arr) e g pr l u i
    (coeff1501 (G:=G) δ) (values1504 a) (fun _ _ _ => rfl)
    (ds := leaf1504 a) (b := productBody1504 (fun j => (a j).body))
    (j := back1504 a) sys R order hd hj ho hr rfl
    (manyForm1504 a) (leafFree1504 a) (fun j => (a j).body) rfl
    (fun j => pieceCode1505 (a j)) (fun _ _ _ _ => rfl)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.populated1505
#print axioms Erdos366.Skeleton.Neutral.slice1505
#print axioms Erdos366.Skeleton.Neutral.assembled1505
#print axioms Erdos366.Skeleton.Neutral.packetPrice1505
