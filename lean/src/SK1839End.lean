import SK1837End
import SK1838End
import SK1506Link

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
open Erdos366.ShadowHeight

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {t : Tree L Unit}
  {J : Type} [Fintype J] [Nonempty J]

variable (m : L → Section1817 E)

def link1839 (a b : Cell1504 G δ tag I t) : Prop :=
  ∃ (e : b.X ≃ a.X × cells1838 Unit G m)
    (he : b.A.IsIso (a.A.prod (digits1830 Unit G tag m)) e),
    Change1833 (fun _ : Unit => a.leaf) m (relabel1494 he (fun _ : Unit => b.leaf))

omit [IsGalois ℚ E] in
theorem connection1839 {f g : Frame G δ Unit tag I t}
    (h : Added1837 m f g) : link1839 m (fromFrame1505 f) (fromFrame1505 g) := by
  cases h with
  | mk _ _ _ _ _ _ h' => exact ⟨Equiv.refl _,fun _ _ _ => Iff.rfl,h'⟩

omit [IsGalois ℚ E] in
theorem batchLink1839 (a b : J → Cell1504 G δ tag I t)
    (h : ∀ j, Added1837 m (toFrame1505 (a j)) (toFrame1505 (b j))) :
    ∃ r, Added1837 m (groupFrame1506 a) r ∧ rewire1494 (groupFrame1506 b) r := by
  have hl (j : J) : link1839 m (a j) (b j) := by
    simpa only [pack1505] using connection1839 m (h j)
  unfold link1839 at hl
  choose e he ch using hl
  have step := jointChange1838 m e he (fun j => (a j).leaf) (fun j => (b j).leaf) ch
  have iso := gatherIso1838 m e he
  have ha : Formed (leaf1504 a) δ I t (Env.pi (fun j => (a j).B)) (back1504 a)
      (productBody1504 (fun j => (a j).body)) (values1504 a) := manyForm1504 a
  have hb : Formed (leaf1504 b) δ I t (Env.pi (fun j => (b j).B)) (back1504 b)
      (productBody1504 (fun j => (b j).body)) (values1504 b) := manyForm1504 b
  refine ⟨_,?_,recode1494 iso hb (leafFree1504 b)⟩
  exact Added1837.mk _ ha (leafFree1504 a) _
    (relabelFormed1494 iso hb) (relabelIndep1494 iso (leafFree1504 b)) step

omit [IsGalois ℚ E] in
theorem clearGroup1839 (a : J → Cell1504 G δ tag I t) (v : FinPlace E) (R : List (Entry L E))
    (h : ∀ j, Cleared1837 m R v (toFrame1505 (a j))) :
    Cleared1837 m R v (groupFrame1506 a) := by
  change ∀ sp : Split E v.resPrime.val, ∀ j l,
    clear1817 sp (over v) (used R l) (m l) ((a j).leaf.L l)
  intro sp j l
  have u := h j
  change ∀ sp : Split E v.resPrime.val, ∀ (_ : Unit) k,
    clear1817 sp (over v) (used R k) (m k) ((a j).leaf.L k) at u
  exact u sp () l

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.link1839
#print axioms Erdos366.Skeleton.Neutral.connection1839
#print axioms Erdos366.Skeleton.Neutral.batchLink1839
#print axioms Erdos366.Skeleton.Neutral.clearGroup1839
