import SK1837End
import SK1748Move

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

variable {β K N X Y U V : Type} [Fintype β] [Fintype K] [Fintype N]
  [Fintype X] [Nonempty X] [Fintype U] [Nonempty U]
  [Fintype Y] [Nonempty Y] [Fintype V] [Nonempty V]
  {tag : β → Sector} {A : Env X} {A' : Env U} {B : Env Y} {B' : Env V}
  {I : Sector} {t : Tree β Unit} {δ : 𝓞 E}
  {j : Y → X} {j' : V → U} {b : Family Y} {b' : Family V}
  {z : Y → K → Extension (batch G) δ} {z' : V → N → Extension (batch G) δ}
  {ds : K → Erdos366.TwoCuts.Leaves E G tag A} {ds' : N → Erdos366.TwoCuts.Leaves E G tag A'}

open Erdos366.UniformStep
open Erdos366.MarkerFee

variable [Nonempty K] [Nonempty N]

open Module Erdos366.LinearGate Erdos366.ReturnGate Erdos366.RestoreGate
open Erdos366.ShadowHeight Erdos366.WidthRange Erdos366.ShadowProduct
open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate Erdos366.BillIdentity
open OAI.NumberTheory.Beal.Profile
open scoped NumberField

variable {C : ℝ} {D₀ r n : ℕ} {c : β → ℝ}

def accurate1840 {v : FinPlace E} (Z : ScaledModel v 0)
    (C : ℝ) (D m r power G : ℕ) (a : ℝ) : Prop :=
  Erdos366.ShadowGate.Ready D (finrank ℚ E) G a ∧ 1 ≤ (G:ℝ) ∧
    ∀ q q' : Erdos366.UniformStep.Stage E G, Move1836 C D m r q q' →
      Erdos366.UniformStep.price Z q ≤ Erdos366.UniformStep.price Z q' +
        Erdos366.UniformStep.loss G (a+power)

omit [IsGalois ℚ E] in
theorem accuracy1840 {v : FinPlace E} {Z : ScaledModel v 0}
    {sys : WindowPrice.System E} (repr : Represents sys Z) (hc : 0 < C)
    (D m r power : ℕ) (a : ℝ) : ∀ᶠ G in atTop, accurate1840 Z C D m r power G a := by
  filter_upwards [Erdos366.ShadowGate.ready_eventually D (finrank ℚ E) a,
    uniform_step1836 repr hc D m r (a+power), field_threshold E] with G ready rate base
  exact ⟨ready,by linarith only [base.1],fun q q' h => (rate q q' h).2.2⟩

omit [IsGalois ℚ E] in
theorem move1840 {v : FinPlace E} {Z : ScaledModel v 0}
    {sys : WindowPrice.System E} (repr : Represents sys Z)
    {power : ℕ} {A₁ : ℝ} (u : accurate1840 Z C D₀ n r power G A₁)
    (p : ℕ → Frame G δ K tag I t)
    (μ : ℕ → β → Section1817 E) (k : ℕ)
    (hp : ∀ i < k, ∃ w, Added1837 (μ i) (p i) w ∧ rewire1494 (p (i+1)) w)
    (ht : Ordered I t) (lab : labels tag t)
    (hd : depth t ≤ D₀) (centered : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector t))
    (pos : ∀ i, 0 < c i)
    (a : ℕ → ℕ) (R : ℕ → List (Entry β E))
    (x : ℕ → K → List (Entry β E))
    (slot : ∀ i < k, ∃ v : FinPlace E, v.resPrime.val = a i ∧
      ∃ sp : Erdos366.BatchGate.Split E v.resPrime.val,
        Placed G v.resPrime.val (R i) ∧
        (∀ l, ready1817 sp (over v) (used (R i) l) (μ i l)) ∧
        Cleared1837 (μ i) (R i) v (p i))
    (l₀ : ∀ i < k, Erdos366.RunFactors.Layout G C n tag t c (a i) (x i) (R i))
    (hx : ∀ i < k, ∀ j, x (i+1) j = x i j ++ R i)
    (sz₀ : ∀ i < k, Sized (C*(G:ℝ)^r) (p i))
    (order : List K) (all : ∀ i, i ∈ order)
    (size : order.length = Fintype.card K)
    {Λ : Type} {W : Λ → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (𝓞 E) (W i)]
    (support : Set ℕ) (outside : ∀ i < k, a i ∉ support)
    (kind : ∀ i, Output E support (W i))
    (φ : ∀ i, (K → Extension (batch G) δ) →ₗ[𝓞 E] W i)
    (h : Λ → ℝ) (hh : ∀ i, 0 ≤ h i ∧ h i ≤ testTop G) (l : List Λ)
    (hk : k ≤ G^power)
    {z w : ℝ} (hz : coded1495 sys D₀ (observe (p 0) order φ h l c (x 0)) z)
    (hw : coded1495 sys D₀ (observe (p k) order φ h l c (x k)) w) :
    z ≤ w + 5 * (G:ℝ)^(-A₁) := by
  refine margins1748 (err1495 u.1 repr _ _ hz) (err1495 u.1 repr _ _ hw) ?_
  apply level_bound u.2.1 hk A₁ (fun j =>
    Erdos366.UniformStep.price Z (observe (p j) order φ h l c (x j)))
  intro i hi
  obtain ⟨v₀,eq,sp,placed,gen,free⟩ := slot i hi
  obtain ⟨q,link,iso⟩ := hp i hi
  have mov := advance_test1837 ht lab hd centered pos v₀ sp placed gen
    (by rw [eq]; exact l₀ i hi : Erdos366.RunFactors.Layout G C n tag t c v₀.resPrime.val (x i) (R i))
    link free (sz₀ i hi) order all size support (by rw [eq]; exact outside i hi) kind φ h hh l
  have hcost := u.2.2 _ _ mov
  rw [← show x (i+1) = fun j => x i j ++ R i from funext (hx i hi),
    priceStable1494 iso] at hcost
  exact hcost

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.accurate1840
#print axioms Erdos366.Skeleton.Neutral.accuracy1840
#print axioms Erdos366.Skeleton.Neutral.move1840
