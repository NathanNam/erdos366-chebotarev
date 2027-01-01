import SK1507Match
import SK1507Bound
import SK1506End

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

open Global366.GainLink.Packet

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493 d G cap))
  (x₀ : Move1493 d G cap)
  (q : Array1497 d p₀ t W) (r : Array1497 d p₀ (x₀::t) W)
  (A : Fin q.p.A → Alphabet d → Cell1504 G δ tag I tree)
  (B : Fin r.p.A → Alphabet d → Cell1504 G δ tag I tree)

def assigned1507 : Array1497 d p₀ t W where
  p := populated1505 d q.p A
  word := q.word
  width := q.width
  top := q.top

def active1507 : Array1497 d p₀ t W := prime1498 d p₀ t (assigned1507 d p₀ t q A)

variable (pr : Finset Nat.Primes) (C : ℝ) (m s k : ℕ)

def aligned1507 (hx : (x₀::t).length < G) : Prop :=
  let j := vacant1498 d t x₀ hx
  let J := Part1498 (Alphabet d) j
  ∀ (e : Fin q.p.A × Alphabet d ≃ Alphabet d × J)
    (f : Fin r.p.A × Alphabet d ≃ Alphabet d × J),
    (∀ z, (e z).1 = q.word z.1 j ∧ (∀ i, (e z).2.1 i = q.word z.1 i.val) ∧ (e z).2.2 = z.2) →
    (∀ z, (f z).1 = z.2 ∧ (∀ i, (f z).2.1 i = r.word z.1 i.val) ∧ (f z).2.2 = r.word z.1 j) →
    ∀ i, linked1506 d pr C m s k (prime1498 d p₀ t q).p (prime1498 d p₀ (x₀::t) r).p A B e f i

omit [IsGalois ℚ E] in
theorem exchange1507 {v : FinPlace E} {Z : ScaledModel v 0}
    {sys : WindowPrice.System E} (repr : Represents sys Z) {D : ℕ}
    (ready : Erdos366.ShadowGate.Ready D (finrank ℚ E) G 2)
    (ht : Ordered I tree) (lab : labels tag tree) (hd : depth tree ≤ D)
    (centered : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector tree))
    (hp : 0 < cap) (hG : (G:ℝ)^6 + (G:ℝ)*cap ≤ testTop G)
    (hx : (x₀::t).length < G)
    (a : aligned1507 d p₀ t x₀ q r A B pr C m s k hx) :
    priced1495 d sys pr (asFactors1497 d p₀ pr t (active1507 d p₀ t q A))
      (asFactors1497 d p₀ pr (x₀::t) (active1507 d p₀ (x₀::t) r B))
      x₀.M x₀.h Z C D m s k := by
  let Q := assigned1507 d p₀ t q A
  let R := assigned1507 d p₀ (x₀::t) r B
  let j := vacant1498 d t x₀ hx
  let g := within1498 j (grid1498 d t) (reorder1498 d x₀.M)
  obtain ⟨e,f,he,hf,hh,ha,hb⟩ := matched1507 d p₀ t x₀ Q R hx
  let u := fun z => depth1498 d p₀ t Q x₀.h (e.symm z)
  have ub : u = atDepth1499 d (prime1498 d p₀ (x₀::t) R).p f 0 := funext hh
  intro l
  refine ⟨tensorBill1500 d p₀ t Q sys pr e g u (l.val+1),
          tensorBill1500 d p₀ (x₀::t) R sys pr f g u (l.val+1),
          (Count d:ℝ) * prefix1500 E pr (l.val+1) G,?_,?_,?_⟩
  · intro i
    let : Nonempty (Part1498 (Alphabet d) j) := ⟨(fun _ => i,i)⟩
    exact readWalk1506 d pr C m s k (prime1498 d p₀ t q).p (prime1498 d p₀ (x₀::t) r).p
      A B e f i repr ready ht lab hd centered (a e f he hf i) g u (l.val+1) (fun b =>
        bounded1507 d p₀ t x₀ Q hp (by omega) hG (e.symm (i,b)))
  · exact decompose1500 d (prime1498 d p₀ t Q).p e g x₀.M x₀.h sys pr (l.val+1) ha
  · rw [ub]
    exact decompose1500 d (prime1498 d p₀ (x₀::t) R).p f g (reserveRows187 d) 0 sys pr
      (l.val+1) hb

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.assigned1507
#print axioms Erdos366.Skeleton.Neutral.active1507
#print axioms Erdos366.Skeleton.Neutral.aligned1507
#print axioms Erdos366.Skeleton.Neutral.exchange1507
