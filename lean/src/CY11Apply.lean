import CY11History
import CY11Extend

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


/-- Start with a fresh family. Reuse its installation for every subsequent
choice of multiplier. The next background can in turn be passed to extend. -/
def CanInstall (E : Type) [Field E] [NumberField E] : Prop :=
    ∀ {G : ℕ} (_hg : 4 ≤ Real.log G)
      {β K X : Type} [Fintype β] [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
      {tag : β → Sector} {A : Env X} {t : Tree β Unit} {I : Sector}
      (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (δ : 𝓞 E)
      (_ht : Ordered I t) (_tagged : labels tag t)
      (_ind : Independent ds),
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (B : Env Y)
      (j : Y → X) (b : Family Y) (y : Y → K → Extension (batch G) δ),
      Formed ds δ I t B j b y ∧
      ∀ m : β → Multiplier E,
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
    (Stage.mk (Λ := Λ) (V := V) ns δ t B' k b' z order φ d l c (fun a => R₀ a ++ R))

theorem start {E : Type} [Field E] [NumberField E] {v : FinPlace E}
    (L : ScaledModel v 0) : CanInstall E := by
  intro G hg β K X _ _ _ _ _ tag A t I ds δ ht lab ind
  obtain ⟨Y,fy,ny,B,j,b,y,h⟩ := make_packets ds δ hg ht lab
  exact ⟨Y,fy,ny,B,j,b,y,h,fun m => Erdos366.UniformStep.extend L hg ds δ ht lab h ind m⟩

/-- One laboratory and invariant mean suffice for every tested history.
The placement and alphabet hypotheses are entirely inside Move. -/
theorem family_comparison (E : Type) [Field E] [NumberField E] :
    ∃ (v : FinPlace E) (L : ScaledModel v 0) (S : WindowPrice.System E),
    Invariant Erdos366.PacketCosts.dilation ∧ Represents S L ∧ S.v₀ = v ∧
    (∀ a : Factor, (L.scale a.val a.property).testPrice.SameTaps S.C) ∧
    CanInstall E ∧
    ∀ (C : ℝ), 0 < C → ∀ D n s : ℕ,
    (∀ P : ℝ, ∀ᶠ G : ℕ in atTop, ∀ q q' : Stage E G, Move C D n s q q' →
      bounded L q ∧ bounded L q' ∧ price L q ≤ price L q' + loss G P) ∧
    (∀ (G m : ℕ) (f : ℕ → Stage E G), History C D n s m f →
      productLetters (f 0) → ∀ j ≤ m, productLetters (f j)) ∧
    (∀ (d : ℕ) (A : ℝ), ∀ᶠ G : ℕ in atTop, ∀ (m : ℕ), m ≤ G^d → ∀ f : ℕ → Stage E G,
      History C D n s m f →
      (∀ j < m, bounded L (f j) ∧ bounded L (f (j+1))) ∧
      price L (f 0) ≤ price L (f m) + 9 / (2 * (G:ℝ)^A)) ∧
    (∀ (d : ℕ) (m : ℕ → ℕ) (f : ∀ G : ℕ, ℕ → Stage E G),
      (∀ᶠ G : ℕ in atTop, m G ≤ G^d ∧ History C D n s (m G) (f G)) →
      ∀ A : ℝ, ∀ᶠ G : ℕ in atTop,
        max (price L (f G 0) - price L (f G (m G))) 0 ≤ 9 / (2 * (G:ℝ)^A)) := by
  obtain ⟨v,L,S,repr,place,taps⟩ := live E
  refine ⟨v,L,S,Erdos366.PacketCosts.invariant,repr,place,taps,
    Erdos366.UniformStep.start L,?_⟩
  intro C hc D n s
  exact ⟨uniform_step repr hc D n s,fun _ _ _ h => products L h,
    uniform_level repr hc D n s,negligible repr hc D n s⟩

end
end Erdos366.UniformStep
