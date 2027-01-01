import SK1834End
import SK1833End
import CX11Step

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
variable {E : Type} [Field E] [NumberField E] {β K : Type} {G : ℕ}
    {c : β → ℝ} {ε M : ℝ} {v : FinPlace E} {R : List (Entry β E)}
    {m : β → Section1817 E}

theorem step_of_bands1835 (sp : Erdos366.BatchGate.Split E v.resPrime.val)
    (pos : ∀ a, 0 < c a) (hM : 0 < M)
    (tops : ∀ r ∈ R, r.height = marker G)
    (small : ∀ r ∈ R, upper c ε r ≤ M)
    (gen : ∀ l, ready1817 sp (over v) (used R l) (m l))
    (cover : ∀ l, ∀ g ∈ used R l, CoversCircle v.resPrime.val R c ε l g) :
    Step1821 v (M * Real.exp ((G:ℝ)/2)) G R c ε M m := by
  exact ⟨sp,hM,rfl,pos,fun r hr =>
    ⟨(tops r hr).ge,fun _ h => h.2.trans (small r hr)⟩,
    gen,fun l g hg => (periods pos tops).mp (cover l g hg)⟩

theorem source_step1835 {E : Type} [Field E] [NumberField E]
    {v : FinPlace E} {L : ScaledModel v 0} {S : WindowPrice.System E} (repr : Represents S L)
    (D n s : ℕ) (P : ℝ) :
    ∀ᶠ G : ℕ in atTop,
    ∀ {β K X : Type} [Fintype β] [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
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
        {v₀ : FinPlace E} {ε M U η : ℝ}
        {R₀ : K → List (Entry β E)} {R : List (Entry β E)} {c : β → ℝ}
        (_clear : ∀ sp : Split E v₀.resPrime.val, ∀ a l,
      clear1817 sp (over v₀) (used R l) (m l) ((ds a).L l))
        (_hd : depth t ≤ D) (_hj : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector t))
        (_split : Erdos366.BatchGate.Split E v₀.resPrime.val)
        (_pos : ∀ a, 0 < c a) (_hM : 0 < M) (_he : 0 ≤ ε)
        (_old : ∀ a, ∀ r ∈ R₀ a, r.height = marker G)
        (_gap : ∀ a, ∀ r ∈ R₀ a, M * Real.exp G ≤ bottom c ε r)
        (_small : ∀ r ∈ R, upper c ε r ≤ M)
        (_gen : ∀ a, ready1817 _split (over v₀) (used R a) (m a))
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
  filter_upwards [fixed_sides1834 repr D n s P, field_threshold E] with G fixed hg
  intro β K X _ _ _ _ _ tag A t I ds δ ht tagged Y fy ny B j b y built
    m ns Z fz nz B' k b' z built' change v₀ ε M U η R₀ R c clear hd hj sp pos hM he
    old gap small gen cover top num wt period lp count mass longest order all size
    Λ V _ _ support outside kind φ d hh l hn hu sizes lengths extra tolerance g
  have gp : 0 < (G:ℝ) := by linarith only [hg.1]
  have left := side_of_formed built
  have right := side_of_formed built'
  have step := step_of_bands1835 sp pos hM top small gen cover
  have earlier := gap_of_bands old gap
  have growth : Growth n G v₀.resPrime.val (rootSector t).mass tag ε R₀ :=
    ⟨lp,fun a => ⟨count a,fun r hr => ⟨mass a r hr,longest a r hr⟩⟩⟩
  have len : ∀ a, ∀ r ∈ R₀ a, 0 < Real.log (r.hi/r.lo) :=
    fun a r hr => (show 0 < 1/(G:ℝ)^s by positivity).trans_le (lengths a r hr)
  have w : Widths G R₀ [] c ε := widths pos he len (by simp)
  have w' : Widths G (fun a => R₀ a ++ R) [] c ε := reset_widths (widths pos he len extra)
  have both : ∀ a, ∀ r ∈ R₀ a ++ R, r.height = marker G :=
    fun a r hr => (List.mem_append.mp hr).elim (old a r) (top r)
  refine ⟨concrete_bdd L g d l order left pos w,concrete_bdd L g d l order right pos w',?_⟩
  rw [net_joint L g d l order left pos w all size old,
      net_joint L g d l order right pos w' all size both]
  exact (fixed ds δ ht tagged left m ns right (change_at1833 change)
    clear hd hj step he earlier top num wt period growth order all size
    (fun i => output_admits (kind i))
    (fun i => output_allowed (kind i) v₀.resPrime.property outside)
    φ d hh l hn hu (all_markers sizes R₀) lengths extra tolerance w w').2.2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.step_of_bands1835
#print axioms Erdos366.Skeleton.Neutral.source_step1835
