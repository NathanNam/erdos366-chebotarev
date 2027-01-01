import CX11Step

namespace Erdos366.SourceCost
open Erdos366.DigitLifts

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

/-- Choose a live price system and a single family of comparison thresholds.
Build the first actual family before the multiplier is specified and both
before the error order or the window and output lists are specified. -/
theorem assembled_step (E : Type) [Field E] [NumberField E] :
    ∃ (v : FinPlace E) (L : ScaledModel v 0) (S : WindowPrice.System E)
       (threshold : ℕ → ℕ → ℕ → ℝ → ℕ),
    Invariant Erdos366.PacketCosts.dilation ∧ Represents S L ∧ S.v₀ = v ∧
    (∀ a : Factor, (L.scale a.val a.property).testPrice.SameTaps S.C) ∧
    ∀ {G : ℕ} (_hg : 4 ≤ Real.log G),
    ∀ {β K X : Type} [Fintype β] [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
      {tag : β → Sector} {A : Env X} {t : Tree β Unit} {I : Sector}
      (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (δ : 𝓞 E)
      (_ht : Ordered I t) (_tagged : labels tag t)
      (_ind : Independent ds),
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (B : Env Y)
      (j : Y → X) (b : Family Y) (y : Y → K → Extension (batch G) δ),
      Formed ds δ I t B j b y ∧ Account B b (overhead E K t G) ∧
      (∀ {w : FinPlace E} {κ : ℝ} (T : ScaledModel w κ) (i : T.ι),
        (Erdos366.TwoCuts.actual T B b).b i = b (T.series.lab i)) ∧
      ∀ m : β → Multiplier E,
      ∃ (ns : K → Erdos366.TwoCuts.Leaves E G tag (A.prod (digits K G tag m)))
      (Z : Type) (_ : Fintype Z) (_ : Nonempty Z) (B' : Env Z)
      (k : Z → X × Erdos366.DigitPrice.Box K (batch G) (fun l => Residue (m l)))
      (b' : Family Z) (z : Z → K → Extension (batch G) δ),
      Formed ns δ I t B' k b' z ∧ Independent ns ∧ Change ds m ns ∧
      Account B' b' (overhead E K t G) ∧
      (∀ {w : FinPlace E} {κ : ℝ} (T : ScaledModel w κ) (i : T.ι),
        (Erdos366.TwoCuts.actual T B' b').b i = b' (T.series.lab i)) ∧
      ∀ (D n s : ℕ) (P : ℝ) (_large : threshold D n s P ≤ G)
        {v₀ : FinPlace E} {ε M U η : ℝ}
        {R₀ : K → List (Entry β E)} {R : List (Entry β E)} {c : β → ℝ}
        (_hd : depth t ≤ D) (_hj : Centered (Erdos366.ShadowGate.radius G) (rootSector t))
        (_split : Erdos366.BatchGate.Split E v₀.resPrime.val)
        (_pos : ∀ a, 0 < c a) (_hM : 0 < M) (_he : 0 ≤ ε)
        (_old : ∀ a, ∀ r ∈ R₀ a, r.height = marker G)
        (_gap : ∀ a, ∀ r ∈ R₀ a, M * Real.exp G ≤ bottom c ε r)
        (_small : ∀ r ∈ R, upper c ε r ≤ M)
        (_gen : ∀ a, Generates (over v₀) (used R a) (m a))
        (_cover : ∀ a, ∀ g ∈ used R a, CoversCircle v₀.resPrime.val R c ε a g)
        (_top : ∀ s ∈ R, s.height = marker G)
        (_num : (R.length:ℝ) ≤ U*G)
        (_wt : ∀ s ∈ R, (tag s.leaf).mass ≤ (rootSector t).mass * U)
        (_period : ∀ l, ∀ g ∈ used R l, nominal R l g ≤ Real.log v₀.resPrime.val + η)
        (_lp : Real.log v₀.resPrime.val ≤ (G:ℝ)^n)
        (_count : ∀ a, ((R₀ a).length:ℝ) ≤ (G:ℝ)^n)
        (_mass : ∀ a, ∀ r ∈ R₀ a, (tag r.leaf).mass ≤ (rootSector t).mass * (G:ℝ)^n)
        (_longest : ∀ a, ∀ r ∈ R₀ a, Real.log (r.hi/r.lo) + 2*ε ≤ (G:ℝ)^n)
        (order : List K) (_all : ∀ a, a ∈ order) (_size : order.length = Fintype.card K)
        {Λ : Type} {V : Λ → Type} [∀ l, AddCommGroup (V l)] [∀ l, Module (𝓞 E) (V l)]
        (support : Set ℕ) (_outside : v₀.resPrime.val ∉ support)
        (_kind : ∀ l, Output E support (V l))
        (φ : ∀ l, (K → Extension (batch G) δ) →ₗ[𝓞 E] V l)
        (d : Λ → ℝ) (_hh : ∀ l, 0 ≤ d l ∧ d l ≤ testTop G) (l : List Λ)
        (_hn : 0 ≤ η) (_hu : 0 ≤ U)
        (_sizes : Envelope ds ((G:ℝ)^s))
        (_lengths : ∀ a, ∀ r ∈ R₀ a, 1/(G:ℝ)^s ≤ Real.log (r.hi/r.lo))
        (_extra : ∀ r ∈ R, 0 < Real.log (r.hi/r.lo))
        (_tolerance : U^2 * (η+2*ε) ≤ 1 / (G:ℝ)^(P+301)),
        let g := fun w => (φ w).toAddMonoidHom
        Mean.Bdd (fun a : Factor =>
          atZero (L.scale a.val a.property) ds B j b y g d l c ε R₀ order) ∧
        Mean.Bdd (fun a : Factor =>
          atZero (L.scale a.val a.property) ns B' k b' z g d l c ε (fun i => R₀ i ++ R) order) ∧
        sourceNet L ds t B j b y g d l c ε R₀ order ≤
          sourceNet L ns t B' k b' z g d l c ε (fun i => R₀ i ++ R) order +
          (4 / (G:ℝ)^P + (G:ℝ)^(-(P+1))/2) := by
  obtain ⟨v,L,S,repr,place,taps⟩ := live E
  choose threshold bound using fun (D n s : ℕ) (P : ℝ) =>
    eventually_atTop.1 (source_step repr D n s P)
  refine ⟨v,L,S,threshold,Erdos366.PacketCosts.invariant,repr,place,taps,?_⟩
  intro G hg β K X _ _ _ _ _ tag A t I ds δ ht tagged ind
  obtain ⟨Y,fy,ny,B,j,b,y,left⟩ := make_packets ds δ hg ht tagged
  refine ⟨Y,fy,ny,B,j,b,y,left,account_of_formed left,fun T i => body_at left T i,?_⟩
  intro m
  obtain ⟨ns,chg⟩ := Erdos366.SourceCost.make_change L ds m
  obtain ⟨Z,fz,nz,B',k,b',z,right⟩ := make_packets ns δ hg ht tagged
  refine ⟨ns,Z,fz,nz,B',k,b',z,right,change_product L chg ind,chg,
    account_of_formed right,fun T i => body_at right T i,?_⟩
  intro D n s P large
  exact bound D n s P G large ds δ ht tagged left m ns right chg

end
end Erdos366.SourceCost
