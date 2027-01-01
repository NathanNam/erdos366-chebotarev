import CY11Move

namespace Erdos366.UniformStep
open Erdos366.DigitLifts Erdos366.SourceCost

noncomputable section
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
set_option maxHeartbeats 10500000
set_option maxRecDepth 11500
open Erdos366.RawPacket Erdos366.ShadowField Erdos366.ShadowProduct
open Erdos366.RingGate Erdos366.ImageGate

open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate Erdos366.BillIdentity
open Erdos366.PacketFamily

open Erdos366.MarkerFee

open OAI.NumberTheory.Beal.Profile
open Erdos366.FreshGate (raw)
open scoped NumberField


variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {L : ScaledModel v 0}
  {S : WindowPrice.System E} {C : ℝ} {D n s G : ℕ}

/-- Retain the supplied left side. Build one right side before seeing
the marker lists, numerical bounds or output test. -/
theorem extend (L : ScaledModel v 0) (hg : 4 ≤ Real.log G)
    {β K X : Type} [Fintype β] [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
      {tag : β → Sector} {A : Env X} {t : Tree β Unit} {I : Sector}
      (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (δ : 𝓞 E)
      (ht : Ordered I t) (tagged : labels tag t)
      {Y : Type} [Fintype Y] [Nonempty Y] {B : Env Y}
      {j : Y → X} {b : Family Y} {y : Y → K → Extension (batch G) δ}
      (left : Formed ds δ I t B j b y)
      (ind : Independent ds) (m : β → Multiplier E) :
    ∃ (ns : K → Erdos366.TwoCuts.Leaves E G tag (A.prod (digits K G tag m)))
      (Z : Type) (_ : Fintype Z) (_ : Nonempty Z) (B' : Env Z)
      (k : Z → X × Erdos366.DigitPrice.Box K (batch G) (fun l => Residue (m l)))
      (b' : Family Z) (z : Z → K → Extension (batch G) δ),
      Formed ns δ I t B' k b' z ∧ Change ds m ns ∧ Independent ns ∧
      ∀ (C : ℝ) (D n s : ℕ)
        {v₀ : FinPlace E}
        {R₀ : K → List (Entry β E)} {R : List (Entry β E)} {c : β → ℝ}
        (_hd : depth t ≤ D) (_hj : Centered (Erdos366.ShadowGate.radius G) (rootSector t))
        (_split : Erdos366.BatchGate.Split E v₀.resPrime.val)
        (_pos : ∀ a, 0 < c a) (_nonempty : R ≠ [])
        (_old : ∀ a, ∀ r ∈ R₀ a, r.height = marker G)
        (_gap : Separate G c R₀ R)
        (_gen : ∀ a, Generates (over v₀) (used R a) (m a))
        (_placed : Placed G v₀.resPrime.val R)
        (_top : ∀ s ∈ R, s.height = marker G)
        (_num : (R.length:ℝ) ≤ C*G)
        (_wt : ∀ s ∈ R, (tag s.leaf).mass ≤ (rootSector t).mass * C)
        (_lp : Real.log v₀.resPrime.val ≤ C * Real.log G ^ n)
        (_count : ∀ a, ((R₀ a).length:ℝ) ≤ C*G)
        (_mass : ∀ a, ∀ r ∈ R₀ a, (tag r.leaf).mass ≤ (rootSector t).mass * C)
        (_longest : ∀ a, ∀ r ∈ R₀ a, width r ≤ C * Real.log G ^ n)
        (order : List K) (_all : ∀ a, a ∈ order) (_size : order.length = Fintype.card K)
        {Λ : Type} {V : Λ → Type} [∀ l, AddCommGroup (V l)] [∀ l, Module (𝓞 E) (V l)]
        (support : Set ℕ) (_outside : v₀.resPrime.val ∉ support)
        (_kind : ∀ l, Output E support (V l))
        (φ : ∀ l, (K → Extension (batch G) δ) →ₗ[𝓞 E] V l)
        (d : Λ → ℝ) (_hh : ∀ l, 0 ≤ d l ∧ d l ≤ testTop G) (l : List Λ)
        (_sizes : Envelope ds (C*(G:ℝ)^s))
        (_lengths : ∀ a, ∀ r ∈ R₀ a, 1/C ≤ width r)
        (_extra : ∀ r ∈ R, 0 < width r),
      Move C D n s
    (Stage.mk (Λ := Λ) (V := V) ds δ t B j b y order φ d l c R₀)
    (Stage.mk (Λ := Λ) (V := V) ns δ t B' k b' z order φ d l c (fun a => R₀ a ++ R)) := by
  obtain ⟨ns,chg⟩ := Erdos366.SourceCost.make_change L ds m
  obtain ⟨Z,fz,nz,B',k,b',z,right⟩ := make_packets ns δ hg ht tagged
  refine ⟨ns,Z,fz,nz,B',k,b',z,right,chg,change_product L chg ind,?_⟩
  intro C D n s v₀ R₀ R c hd hj sp pos ne old gap gen placed top num wt lp count mass longest
    order all size Λ V _ _ support outside kind φ d hh l sizes lengths extra
  exact Move.step ds δ ht tagged left m ns right chg hd hj sp pos ne old gap gen placed
    top num wt lp count mass longest order all size support outside kind φ d hh l sizes lengths extra

end
end Erdos366.UniformStep
