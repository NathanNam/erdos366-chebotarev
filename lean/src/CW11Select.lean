import CW11Continue
import CW11Choose

namespace Erdos366.DigitLifts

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

/-- A single choice performs both jobs. First obtain an ideal-preserving
bounded generator at every leaf and install the corresponding bounded
alphabets. Then use those very alphabets for the two-price comparison.
All later lists inherit a polynomial height bound. -/
theorem select_resume {E : Type} [Field E] [NumberField E]
    {v : FinPlace E} {L : ScaledModel v 0} {S : WindowPrice.System E} (repr : Represents S L)
    (D n s : ℕ) (P : ℝ) (npos : 0 < n) :
    ∀ᶠ G : ℕ in atTop,
    ∀ {β K X : Type} [Fintype β] [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
      {tag : β → Sector} {A : Env X} {t : Tree β Unit} {I : Sector}
      (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (δ : 𝓞 E)
      (_ht : Ordered I t) (_tagged : labels tag t)
      {Y : Type} [Fintype Y] [Nonempty Y] {B : Env Y}
      {j : Y → X} {b : Family Y} {y : Y → K → Extension (batch G) δ}
      (lhs : Side ds (batch_positive G) δ I t B j b y) (_ind : Independent ds),
    let hb := batch_positive G
    ∀ (m₀ : β → Multiplier E) {v₀ : FinPlace E} {ξ ε M : ℝ}
      {R₀ : K → List (Entry β E)} {R : List (Entry β E)} {c : β → ℝ}
      (_original : Step v₀ ξ G R c ε M m₀)
      (_growth : Growth n G v₀.resPrime.val (rootSector t).mass tag ε R₀)
      (_initial : Envelope ds ((G:ℝ)^s)),
      ∃ m : β → Multiplier E, ∃ step : Step v₀ ξ G R c ε M m,
      (∀ l, used R l = ∅ → (m l).value = 1) ∧ Generators m ((G:ℝ)^(n+1)) ∧
      ∃ (ns : K → Erdos366.TwoCuts.Leaves E G tag (A.prod (digits K G tag m)))
      (Z : Type) (_ : Fintype Z) (_ : Nonempty Z) (B' : Env Z)
      (k : Z → X × Erdos366.DigitPrice.Box K (batch G) (fun l => Residue (m l)))
      (b' : Family Z) (z : Z → K → Extension (batch G) δ),
      ∃ rhs : Side ns hb δ I t B' k b' z, Independent ns ∧
      (∀ {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) (a : K),
        Enlarged m a ((ds a).data L) (with_digits m (ns a) L)) ∧
      ImageOf ds m ns ∧ Propagates ds m ns ∧
      Follows ds ns ((G:ℝ)^(n+1)) ∧
      Envelope ns ((G:ℝ)^(max s (n+1)+1)) ∧
      (∀ R' : K → List (Entry β E), Heights ns R' ((G:ℝ)^(max s (n+1)+1))) ∧
      ∀ {U η : ℝ}
        (_hd : depth t ≤ D) (_hj : Centered (Erdos366.ShadowGate.radius G) (rootSector t))
        (_he : 0 ≤ ε)
        (_sep : ∀ a, ∀ r ∈ R₀ a, Earlier G M c ε r)
        (_top : ∀ s ∈ R, s.height = marker G)
        (_num : (R.length:ℝ) ≤ U*G)
        (_wt : ∀ s ∈ R, (tag s.leaf).mass ≤ (rootSector t).mass * U)
        (_period : ∀ l, ∀ g ∈ used R l, nominal R l g ≤ Real.log v₀.resPrime.val + η)
        (order : List K) (_all : ∀ a, a ∈ order) (_size : order.length = Fintype.card K)
        {Λ : Type} {V : Λ → Type} [∀ l, AddCommGroup (V l)] [∀ l, Module (𝓞 E) (V l)]
        (_ok : ∀ l, Admits (V l)) (_good : ∀ l, Allowed v₀.resPrime.val (V l))
        (φ : ∀ l, (K → Extension (batch G) δ) →ₗ[𝓞 E] V l)
        (d : Λ → ℝ) (_hh : ∀ l, 0 ≤ d l ∧ d l ≤ testTop G) (l : List Λ)
        (_hn : 0 ≤ η) (_hu : 0 ≤ U)
        (_lengths : Long R₀ (1/(G:ℝ)^s))
        (_extra : ∀ r ∈ R, 0 < Real.log (r.hi/r.lo))
        (_tolerance : U^2 * (η+2*ε) ≤ 1 / (G:ℝ)^(P+301)),
        ∃ (width : Widths G R₀ [] c ε) (width' : Widths G (fun a => R₀ a ++ R) [] c ε),
        let q := (Erdos366.TwoCuts.plan ds lhs.1 step.2.2.2.1 width).marks order
        let q' := (Erdos366.TwoCuts.plan ns rhs.1 step.2.2.2.1 width').marks order
        let N := (Fintype.card K:ℝ) * batch G * (rootSector t).mass
        let g := fun w => (φ w).toAddMonoidHom
        Mean.Bdd (fun a : Factor => reading (L.scale a.val a.property) B b y g d l q) ∧
        Mean.Bdd (fun a : Factor => reading (L.scale a.val a.property) B' b' z g d l q') ∧
        jointCost L B b y g d l q (∑ i, capacity (batch G) tag ε (R₀ i)) N ≤
          jointCost L B' b' z g d l q' (∑ i, capacity (batch G) tag ε (R₀ i ++ R)) N +
          (4 / (G:ℝ)^P + (G:ℝ)^(-(P+1))/2) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.log (unitCost E))
  filter_upwards [bounded_resume repr D n s P, field_threshold E, eventually_ge_atTop N]
    with G nextStep data hg
  have g4 := data.1
  have g1 : 1 ≤ (G:ℝ) := by linarith
  have ufix : Real.log (unitCost E) ≤ (G:ℝ)^n := by
    refine (hN.le.trans (by exact_mod_cast hg : (N:ℝ) ≤ (G:ℝ))).trans ?_
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero npos.ne'
    rw [pow_succ]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ g1)
  intro β K X _ _ _ _ _ tag A t I ds δ ht tagged Y fy ny B j b y left ind hb
    m₀ v₀ ξ ε M R₀ R c original growth initial
  obtain ⟨m,step,one,gen,logp⟩ := polynomial_step original (by linarith) ufix growth.1
  obtain ⟨ns,Z,fz,nz,B',k,b',z,right,newInd,ex,image,prop,applyStep⟩ :=
    nextStep ds δ ht tagged left ind m
  have follow : Follows ds ns ((G:ℝ)^(n+1)) := ⟨m,v₀,ξ,ε,M,R,c,image,step,gen,logp⟩
  have sized : Envelope ns ((G:ℝ)^(max s (n+1)+1)) := by
    apply envelope_mono (prop step initial gen).1
    let W := (G:ℝ)^(max s (n+1))
    have wp : 1 ≤ W := one_le_pow₀ g1
    have h : (G:ℝ)^s ≤ W := pow_le_pow_right₀ g1 (le_max_left _ _)
    have k' : (G:ℝ)^(n+1) ≤ W := pow_le_pow_right₀ g1 (le_max_right _ _)
    have two : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    have digit : Real.log (fieldCost E * v₀.resPrime.val) ≤ W + W := by
      have hp : (0:ℝ) < v₀.resPrime.val := by exact_mod_cast v₀.resPrime.property.pos
      rw [Real.log_mul (zero_lt_one.trans_le (fieldCost_ge E)).ne' hp.ne']
      exact add_le_add ((data.2 (n+1) (Nat.succ_pos n)).trans k') (logp.trans k')
    have big : W * 4 ≤ W * G := mul_le_mul_of_nonneg_left g4 (zero_le_one.trans wp)
    unfold nextHeight
    rw [pow_succ (G:ℝ) (max s (n+1)), ← le_sub_iff_add_le]
    exact max_le (by linarith only [h,k',wp,two,big]) (by linarith only [digit,wp,two,big])
  refine ⟨m,step,one,gen,ns,Z,fz,nz,B',k,b',z,right,newInd,ex,image,prop,follow,
    sized,all_markers sized,?_⟩
  intro U η hd hj he sep top num wt period order all size Λ V _ _ ok good φ d hh l hn hu
    lengths extra tolerance
  exact applyStep hd hj step he sep top num wt period growth order all size
    ok good φ d hh l hn hu (all_markers initial R₀) lengths extra tolerance

end
end Erdos366.DigitLifts
