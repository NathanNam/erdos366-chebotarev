import DD12Layout

namespace Erdos366.SingleRuns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts
variable {E : Type} [Field E] [NumberField E] {p : ℕ}

open Erdos366.SourceCost Erdos366.UniformStep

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


open Erdos366.Phases Erdos366.GroupOrder
open Erdos366.RunFactors (Closing Singles Frame Sized Added Slot observe)

theorem increase_single {β : Type} {G : ℕ} {W V : ℝ}
    {r : Gal(E/ℚ) → List (Entry β E)} {q : Gal(E/ℚ) → ℕ} (le : W ≤ V)
    (h : Singles G W q r) : Singles G V q r := by
  obtain ⟨p,v,l,g,u,hp,s,hg,small,rest⟩ := h
  exact ⟨p,v,l,g,u,hp,s,hg,small.trans le,rest⟩

theorem increase_last {β : Type} {G : ℕ} {W V : ℝ}
    {r : List (Entry β E)} {q : ℕ} (le : W ≤ V)
    (h : Closing G W q r) : Closing G V q r :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1.trans le,h.2.2.2.2⟩

/-- The level comparison applied to the exact sequence constructed
from the common array. All bounds on lists here concern the old
prefixes and the completion. There is no free step ordering, list
recursion, per-step layout, placement, or comparison premise. -/
theorem run_comparison [IsGalois ℚ E] {v : FinPlace E} {L : ScaledModel v 0}
    {S : WindowPrice.System E} (repr : Represents S L)
    {C : ℝ} (hc : 1 ≤ C) (D n u d : ℕ) (A : ℝ) :
    ∀ᶠ G : ℕ in atTop,
    ∀ {β K : Type} [Fintype β] [Fintype K] [Nonempty K]
      {k e : ℕ} {δ : 𝓞 E} {tag : β → Sector} {I : Sector} {tree : Tree β Unit}
      {V : ℝ} {c : β → ℝ}
      (B : Board β E G k e) (s : Fin (k+1)) (a : Fin G) (j : Fin (G^2))
      (x : Fin (lengthOf B) → Fin (k+1) → ℝ) (t : Fin (lengthOf B) → ℝ)
      (old : K → List (Raw (lengthOf B) β E)) (p : ℕ) (q : Block B s → ℕ),
    count B s + 1 ≤ G^d → Ordered I tree → labels tag tree → depth tree ≤ D →
    Centered (Erdos366.ShadowGate.radius G) (rootSector tree) →
    (∀ i, 0 < c i) → (∀ i, |Real.log (c i)| ≤ (G:ℝ)/2) →
    (∀ i, (tag i).mass ≤ (rootSector tree).mass * C) →
    1 ≤ V → Real.log (fieldCost E) ≤ V → 2*V*(((count B s+1:ℕ):ℝ)+1) ≤ C*(G:ℝ)^u →
    top k (Real.log G) ≤ V → top k (Real.log G) ≤ C * Real.log G ^ n →
    B.C + 2 + Erdos366.RunFactors.budget E ≤ (Real.log G)^8 →
    Erdos366.GroupOrder.Placed G B.J B.P B.R e x t → Limits B s a j old C (top k (Real.log G)) →
    B.R (some s) = Real.log p → p.Prime → Split E p → Nonempty (PPlace E p) →
    (∀ b, Near B s b (q b)) →
    ∀ start : Frame G δ K tag I tree, Sized V start →
    ∃ (m : Steps B s → β → Multiplier E) (f : ℕ → Frame G δ K tag I tree),
      (∀ h, Slot G V (prime B s p q h) (translated B s a j t h) (m h)) ∧
      (∀ i, ∃ z : ℤ, z ≠ 0 ∧ ∏ h, ((m h i).value : E) = (z:E)) ∧
      f 0 = start ∧ (∀ h ≤ count B s + 1, Sized (2*V*((h:ℝ)+1)) (f h)) ∧
      (∀ h : Steps B s, Added (m h) (f h.val) (f (h.val+1))) ∧
      ∀ (order : List K), (∀ i, i ∈ order) → order.length = Fintype.card K →
      ∀ {Λ : Type} {W : Λ → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (𝓞 E) (W i)]
        (support : Set ℕ), p ∉ support → (∀ b, q b ∉ support) → (∀ i, Output E support (W i)) →
      ∀ (φ : ∀ i, (K → Extension (batch G) δ) →ₗ[𝓞 E] W i)
        (depths : Λ → ℝ), (∀ i, 0 ≤ depths i ∧ depths i ≤ testTop G) → ∀ l : List Λ,
      let z := fun h => observe (f h) order φ depths l c (lists B s a j t old h)
      History C D n u (count B s+1) z ∧
        max (price L (z 0) - price L (z (count B s+1))) 0 ≤ 9 / (2 * (G:ℝ)^A) := by
  filter_upwards [Erdos366.RunFactors.level repr (zero_lt_one.trans_le hc) D n u d A,
    log_large 1] with G lev hl
  intro β K _ _ _ k e δ tag I tree V c B s a j x t old p q
    count_ok ht lab hd centered pos small mass one fixed limit vtop poly big
    place limits eq hp sp vv supply start init
  have close := indexed_closing B s a j t p q place eq hp sp vv
  have last := increase_last vtop close
  have runs := fun b => increase_single vtop (indexed_singles B s a j t p q hl big supply b)
  have lp : ∀ h, Real.log (prime B s p q h) ≤ top k (Real.log G) := by
    intro h
    obtain ⟨w,rfl⟩ := (index B s).surjective h
    cases w with
    | none => exact close.2.2.2.1
    | some z =>
      rw [prime_one]
      exact (le_add_of_nonneg_right (Erdos366.RunFactors.budget_nonneg E)).trans
        (prime_size B s z.1 hl big (supply z.1).2.2.2.2)
  have layout := layouts B s a j t old place.2.1 limits hc le_rfl pos small mass poly
    (prime B s p q) lp
  obtain ⟨ms,f,slots,prod,first,sizes,added,tests⟩ :=
    lev (δ:=δ) (ps:=prime B s p q) (R:=translated B s a j t) (lists:=lists B s a j t old)
      count_ok ht lab hd centered pos one fixed limit (index B s) last runs layout
      (append_rule B s a j t old) start init
  refine ⟨ms,f,slots,prod,first,sizes,added,?_⟩
  intro order all nK Λ W _ _ support pobj qobj kinds φ depths bound l
  exact tests order all nK support (outside B s p q pobj qobj) kinds φ depths bound l

end
end Erdos366.SingleRuns
