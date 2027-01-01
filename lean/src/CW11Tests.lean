import CW11Product
import CW11Family

namespace Erdos366.DigitLifts

/- Adapted from fee711/CU11Continue.lean, 1–127. -/
noncomputable section
open Erdos366.MarkerFee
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

/-- Reuse an arbitrary previous installation and its observation offer.
The right output is already written as the next old list. -/
theorem resume_tests (E : Type) [Field E] [NumberField E] (D n s : ℕ) (P : ℝ) :
    ∀ᶠ G : ℕ in atTop,
    ∀ {β K X : Type} [Fintype β] [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
      {tag : β → Sector} {A : Env X} {t : Tree β Unit} {I : Sector}
      (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (δ : 𝓞 E)
      (_ht : Ordered I t) (_tagged : labels tag t)
      {Y : Type} [Fintype Y] [Nonempty Y] {B : Env Y}
      {j : Y → X} {b : Family Y} {y : Y → K → Extension (batch G) δ} {T : Test E B}
      (lhs : Side ds (batch_positive G) δ I t B j b y) (off : Offers t B b y T),
    let hb := batch_positive G
    ∀ m : β → Multiplier E,
      ∃ (ns : K → Erdos366.TwoCuts.Leaves E G tag (A.prod (digits K G tag m)))
      (Z : Type) (_ : Fintype Z) (_ : Nonempty Z) (B' : Env Z)
      (k : Z → X × Erdos366.DigitPrice.Box K (batch G) (fun l => Residue (m l)))
      (b' : Family Z) (z : Z → K → Extension (batch G) δ) (T' : Test E B'),
      ∃ rhs : Side ns hb δ I t B' k b' z, ∃ off' : Offers t B' b' z T',
      (∀ {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) (a : K),
        Enlarged m a ((ds a).data L) (with_digits m (ns a) L)) ∧
      ∀ {v₀ : FinPlace E} {ξ ε M U η : ℝ}
        {R₀ : K → List (Entry β E)} {R : List (Entry β E)} {c : β → ℝ}
        (_hd : depth t ≤ D) (_hj : Centered (Erdos366.ShadowGate.radius G) (rootSector t))
        (step : Step v₀ ξ G R c ε M m) (_he : 0 ≤ ε)
        (_sep : ∀ a, ∀ r ∈ R₀ a, Earlier G M c ε r)
        (_top : ∀ s ∈ R, s.height = marker G)
        (_num : (R.length:ℝ) ≤ U*G)
        (_wt : ∀ s ∈ R, (tag s.leaf).mass ≤ (rootSector t).mass * U)
        (_period : ∀ l, ∀ g ∈ used R l, nominal R l g ≤ Real.log v₀.resPrime.val + η)
        (_growth : Growth n G v₀.resPrime.val (rootSector t).mass tag ε R₀)
        (order : List K) (_all : ∀ a, a ∈ order) (_size : order.length = Fintype.card K)
        {Λ : Type} {V : Λ → Type} [∀ l, AddCommGroup (V l)] [∀ l, Module (𝓞 E) (V l)]
        (_ok : ∀ l, Admits (V l)) (_good : ∀ l, Allowed v₀.resPrime.val (V l))
        (φ : ∀ l, (K → Extension (batch G) δ) →ₗ[𝓞 E] V l)
        (d : Λ → ℝ) (_hh : ∀ l, 0 ≤ d l ∧ d l ≤ testTop G) (l : List Λ)
        (_hn : 0 ≤ η) (_hu : 0 ≤ U)
        (_sizes : Heights ds R₀ ((G:ℝ)^s)) (_lengths : Long R₀ (1/(G:ℝ)^s))
        (_extra : ∀ r ∈ R, 0 < Real.log (r.hi/r.lo))
        (_tolerance : U^2 * (η+2*ε) ≤ 1 / (G:ℝ)^(P+301)),
        ∃ (width : Widths G R₀ [] c ε) (width' : Widths G (fun a => R₀ a ++ R) [] c ε),
        let q := (Erdos366.TwoCuts.plan ds lhs.1 step.2.2.2.1 width).marks order
        let q' := (Erdos366.TwoCuts.plan ns rhs.1 step.2.2.2.1 width').marks order
        let N := (Fintype.card K:ℝ) * batch G * (rootSector t).mass
        let u := (off.2 (fun w => (φ w).toAddMonoidHom) d l).choose
        let u' := (off'.2 (fun w => (φ w).toAddMonoidHom) d l).choose
        (tapList u d l).Taps ∧ (tapList u' d l).Taps ∧
          ∀ S : WindowPrice.System E,
          Erdos366.BillIdentity.netCost S.C T (tapList u d l + tests q)
              (∑ i, capacity (batch G) tag ε (R₀ i)) N ≤
            Erdos366.BillIdentity.netCost S.C T' (tapList u' d l + tests q')
              (∑ i, capacity (batch G) tag ε (R₀ i ++ R)) N +
            4 / (G:ℝ)^P := by
  filter_upwards [adequate_eventually E D n (P+1),
    rates_eventually (finrank ℚ E) P n s (Nat.cast_nonneg _)] with G rate rates
  intro β K X _ _ _ _ _ tag A t I ds δ ht tagged Y fy ny B j b y T left offer hb m
  choose ns expandedAt using fun a => install m a (ds a)
  obtain ⟨Z,fz,nz,B',k,b',z,right⟩ := build_side ns hb δ rate.1.1 ht tagged
  obtain ⟨T',offer'⟩ := right.2.1
  have ex : ∀ {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) (a : K),
      Enlarged m a ((ds a).data L) (with_digits m (ns a) L) :=
    fun L a => expandedAt a L
  refine ⟨ns,Z,fz,nz,B',k,b',z,T',right,offer',ex,?_⟩
  intro v₀ ξ ε M U η R₀ R c hd hj step he sep top num wt period growth order all size
    Λ V _ _ ok good φ d hh l hn hu sizes lengths extra tolerance
  have hg : 0 < (G:ℝ) := by linarith only [rates.1]
  have hw : 0 < 1/(G:ℝ)^s := by positivity
  have len : ∀ a, ∀ r ∈ R₀ a, 0 < Real.log (r.hi/r.lo) :=
    fun a r hr => hw.trans_le (lengths a r hr)
  have pos := step.2.2.2.1
  have width : Widths G R₀ [] c ε := widths pos he len (by simp)
  have width' : Widths G R₀ R c ε := widths pos he len extra
  have hω : 0 < (rootSector t).mass := by
    by_contra! hle
    have h0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 4 by norm_num) hle)
      (Real.exp_pos (2*(Real.log (G:ℝ))^4)).le
    exact (not_lt_of_ge h0) (lt_of_lt_of_le zero_lt_one (root_lower hj))
  obtain ⟨tu,tu',cmp⟩ := scalar_price left right offer offer' ex rate hd hj ht tagged
    step he sep top num wt period growth
    order all size ok good φ d hh l hn hu width width'
  refine ⟨width,reset_widths width',tu,tu',?_⟩
  intro S
  have fee := normalized_fee (v := v₀) (Erdos366.TwoCuts.plan ds left.1 pos width)
    order size _ tu hω step.2.1 step.2.2.1 he (by positivity) hw
    (pull_heights left.1 pos width sizes) lengths sep growth
  have first := cmp S
  rw [reset_marks ns right.1 pos width' (reset_widths width') order] at first
  refine first.trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl ((add_le_add le_rfl fee).trans (rates.2 U η ε tolerance))

end

end Erdos366.DigitLifts
