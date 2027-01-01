import CT11Expand
import CT11Side
namespace Erdos366.PacketFamily
noncomputable section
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
set_option maxHeartbeats 10500000
set_option maxRecDepth 11500
open Erdos366.RawPacket Erdos366.ShadowField Erdos366.ShadowProduct
open Erdos366.RingGate Erdos366.ImageGate
variable {E : Type} [Field E] [NumberField E] {G : ℕ}
    {β K X : Type} [Fintype β] {tag : β → Sector} {A : Env X} {t : Tree β Unit}
variable [Fintype X] [Nonempty X] [Fintype K] {I : Sector}
    {Y : Type} [Fintype Y] [Nonempty Y] {B : Env Y}
    {j : Y → X} {b : Family Y} {δ : 𝓞 E} {hb : 0 < batch G}
open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate Erdos366.BillIdentity
variable {Z : Type} [Fintype Z] [Nonempty Z]
  {D n : ℕ} {v₀ : FinPlace E} {ξ ε M C U η : ℝ} {m : β → Multiplier E}
  {R₀ : K → List (Entry β E)} {R : List (Entry β E)} {c : β → ℝ}
  {B' : Env Z} {b' : Family Z}
  {k : Z → X × Erdos366.DigitPrice.Box K (batch G) (fun l => Residue (m l))}
  {ds : K → Erdos366.TwoCuts.Leaves E G tag A}
  {ns : K → Erdos366.TwoCuts.Leaves E G tag (A.prod (digits K G tag m))}
  {y : Y → K → Extension (batch G) δ} {z : Z → K → Extension (batch G) δ}

/-- Fix the background test outside the quantifier over observations. -/
def Offers (t : Tree β Unit) (B : Env Y) (b : Family Y)
    (y : Y → K → Extension (batch G) δ) (T : Test E B) : Prop :=
  T.Taps ∧
  ∀ {Λ : Type} {V : Λ → Type} [∀ w, AddCommGroup (V w)]
    (g : ∀ w, (K → Extension (batch G) δ) →+ V w) (d : Λ → ℝ) (l : List Λ),
    ∃ codes : ∀ w, Table E B (rootSector t) (g w ∘ y), (tapList codes d l).Taps ∧
    ∀ {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) (a : List (Mark E B)),
      |Asymptotic.st (mixed L (Erdos366.TwoCuts.actual L B b) g d l (fun _ => y)
        (askAt L a (fun _ => id))) - labBill L T (tapList codes d l) a| ≤ overhead E K t G

/-- Choose both families and their background tests before the
laboratory, the list of markers and the mixed observations. -/
theorem both (ds : K → Erdos366.TwoCuts.Leaves E G tag A)
    (hb : 0 < batch G) (δ : 𝓞 E) (hg : 4 ≤ Real.log G)
    (ht : Ordered I t) (tagged : labels tag t) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (B : Env Y)
      (j : Y → X) (b : Family Y) (y : Y → K → Extension (batch G) δ) (T : Test E B),
      Side ds hb δ I t B j b y ∧ Offers t B b y T ∧
      ∀ m : β → Multiplier E,
      ∃ (ns : K → Erdos366.TwoCuts.Leaves E G tag (A.prod (digits K G tag m)))
      (Z : Type) (_ : Fintype Z) (_ : Nonempty Z) (B' : Env Z)
      (k : Z → X × Erdos366.DigitPrice.Box K (batch G) (fun l => Residue (m l)))
      (b' : Family Z) (z : Z → K → Extension (batch G) δ) (T' : Test E B'),
      Side ns hb δ I t B' k b' z ∧ Offers t B' b' z T' ∧
      ∀ {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) (a : K),
        Expanded m a ((ds a).data L) (with_digits m (ns a) L) := by
  obtain ⟨Y,fy,ny,B,j,b,y,left⟩ := build_side ds hb δ hg ht tagged
  obtain ⟨T,offer⟩ := left.2.1
  refine ⟨Y,fy,ny,B,j,b,y,T,left,offer,?_⟩
  intro m
  choose ns ex using fun a => fixed_change m a (ds a)
  obtain ⟨Z,fz,nz,B',k,b',z,right⟩ := build_side ns hb δ hg ht tagged
  obtain ⟨T',offer'⟩ := right.2.1
  exact ⟨ns,Z,fz,nz,B',k,b',z,T',right,offer',
    fun L a => ex a L⟩

end
end Erdos366.PacketFamily
