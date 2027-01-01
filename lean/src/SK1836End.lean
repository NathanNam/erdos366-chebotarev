import SK1835End
import CY11Bound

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


omit [IsGalois ℚ E]
open Erdos366.SourceCost
open Erdos366.DigitLifts
open Erdos366.BatchGate (Split)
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
open Erdos366.UniformStep
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {L : ScaledModel v 0}
  {S : WindowPrice.System E} {C : ℝ} {D n s G : ℕ}

inductive Move1836 (C : ℝ) (D n s : ℕ) : Erdos366.UniformStep.Stage E G → Erdos366.UniformStep.Stage E G → Prop where
  | step
      {β K X : Type} [Fintype β] [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
      {tag : β → Sector} {A : Env X} {t : Tree β Unit} {I : Sector}
      (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (δ : 𝓞 E)
      (_ht : Ordered I t) (_tagged : labels tag t)
      {Y : Type} [Fintype Y] [Nonempty Y] {B : Env Y}
      {j : Y → X} {b : Family Y} {y : Y → K → Extension (batch G) δ}
      (_lhs : Formed ds δ I t B j b y)
      (m : β → Section1817 E)
      (ns : K → Erdos366.TwoCuts.Leaves E G tag (A.prod (digits1830 K G tag m)))
      {Z : Type} [Fintype Z] [Nonempty Z] {B' : Env Z}
      {k : Z → X × Erdos366.DigitPrice.Box K (batch G) (fun l => (m l).A)}
      {b' : Family Z} {z : Z → K → Extension (batch G) δ}
      (_rhs : Formed ns δ I t B' k b' z)
      (_change : Change1833 ds m ns)
        {v₀ : FinPlace E}
        {R₀ : K → List (Entry β E)} {R : List (Entry β E)} {c : β → ℝ}
        (_clear : ∀ sp : Split E v₀.resPrime.val, ∀ a l,
      clear1817 sp (over v₀) (used R l) (m l) ((ds a).L l))
        (_hd : depth t ≤ D) (_hj : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector t))
        (_split : Erdos366.BatchGate.Split E v₀.resPrime.val)
        (_pos : ∀ a, 0 < c a) (_nonempty : R ≠ [])
        (_old : ∀ a, ∀ r ∈ R₀ a, r.height = marker G)
        (_gap : Separate G c R₀ R)
        (_gen : ∀ a, ready1817 _split (over v₀) (used R a) (m a))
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
        (_extra : ∀ r ∈ R, 0 < width r)
        : Move1836 C D n s
          (Erdos366.UniformStep.Stage.mk (Λ := Λ) (V := V) ds δ t B j b y order φ d l c R₀)
          (Erdos366.UniformStep.Stage.mk (Λ := Λ) (V := V) ns δ t B' k b' z order φ d l c (fun a => R₀ a ++ R))

#print axioms Move1836

theorem preserve1836 (L : ScaledModel v 0) {q q' : Erdos366.UniformStep.Stage E G} (h : Move1836 C D n s q q')
    (ind : productLetters q) : productLetters q' := by
  cases h with
  | @step β K X _ _ _ _ _ tag A t I ds δ ht lab Y _ _ B j b y left m ns Z _ _ B' k b' z right chg
      v₀ R₀ R c clear hd hj sp pos ne old gap gen placed top num wt lp count mass longest order all size
      Λ V _ _ support outside kind φ d hh l sizes lengths extra =>
    exact change_product1833 L chg (fun a l =>
      inject1817 sp (over v₀) _ _ (gen l) _ (clear sp a l)) ind

theorem uniform_step1836 (repr : Represents S L) (hc : 0 < C) (D n s : ℕ) (P : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ q q' : Erdos366.UniformStep.Stage E G, Move1836 C D n s q q' →
      Erdos366.UniformStep.bounded L q ∧ Erdos366.UniformStep.bounded L q' ∧ Erdos366.UniformStep.price L q ≤ Erdos366.UniformStep.price L q' + Erdos366.UniformStep.loss G P := by
  filter_upwards [source_step1835 repr D (n+2) (s+1) P,field_threshold E,log_large (P+304),
    log_large 1,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)]
    with G bound base cutoff hl hcg
  have hg : 4 ≤ (G:ℝ) := base.1
  have h₂ : 2 ≤ (G:ℝ) := by linarith only [hg]
  have h₁ : 1 ≤ (G:ℝ) := by linarith only [hg]
  have gp : 0 < (G:ℝ) := hc.trans_le hcg
  intro q q' mv
  cases mv with
  | @step β K X _ _ _ _ _ tag A t I ds δ ht lab Y _ _ B j b y left m ns Z _ _ B' k b' z right chg
      v₀ R₀ R c clear hd hj sp pos ne old gap gen placed top num wt lp count mass longest order all size
      Λ V _ _ support outside kind φ d hh l sizes lengths extra =>
    obtain ⟨M,hM,sep,small⟩ := separator h₂ pos ne gap
    obtain ⟨period,cover⟩ := placement v₀.resPrime.property hl pos placed
    have x := poly_bound h₁ hc.le hcg n
    have hpow : C ≤ (G:ℝ)^(n+2) := by
      have h := old_count h₁ hcg n
      exact (le_mul_of_one_le_right hc.le h₁).trans h
    have big : Real.log v₀.resPrime.val ≤ (G:ℝ)^(n+2) := by
      rw [pow_succ _ (n+1)]
      exact (lp.trans x).trans (le_mul_of_one_le_right (by positivity) h₁)
    exact bound ds δ ht lab left m ns right chg clear hd hj sp pos hM (pad_pos G).le
      old sep small gen cover top (num.trans (mul_le_mul_of_nonneg_right hcg gp.le))
      (fun r hr => (wt r hr).trans (mul_le_mul_of_nonneg_left hcg (rootSector t).mass_pos.le))
      period big (fun a => (count a).trans (old_count h₁ hcg n))
      (fun a r hr => (mass a r hr).trans (mul_le_mul_of_nonneg_left hpow (rootSector t).mass_pos.le))
      (fun a r hr => (add_le_add_left (longest a r hr) _).trans (upper_length hg hc.le hcg n))
      order all size support outside kind φ d hh l le_rfl gp.le
      (envelope_mono sizes (height_bound hcg s))
      (fun a r hr => (lower_length h₁ hc hcg s).trans (lengths a r hr))
      extra (pad_budget gp hl cutoff)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.preserve1836
#print axioms Erdos366.Skeleton.Neutral.uniform_step1836
