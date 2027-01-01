import CX11Fixed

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
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E}
    {G : ℕ} {β K X Y : Type} [Fintype β] {tag : β → Sector} {A : Env X}
    {B : Env Y} {j : Y → X} {c : β → ℝ} {ε : ℝ}
    {R : K → List (Entry β E)}
variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype K]
    {I : Sector} {t : Tree β Unit} {δ : 𝓞 E} {b : Family Y}
    {y : Y → K → Extension (batch G) δ}
    {Λ : Type} {V : Λ → Type} [∀ w, AddCommGroup (V w)]

/-- Actual full construction data for a family of two-cut trees. Keep
the output vectors before applying the integral coordinate table. -/
def Formed (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (δ : 𝓞 E)
    (I : Sector) (t : Tree β Unit) (B : Env Y) (j : Y → X) (b : Family Y)
    (y : Y → K → Extension (batch G) δ) : Prop :=
  ∃ (a₀ : K → β → ℝ) (z : K → Y → Vec (Coord E G)),
    BuiltOn E A (table (batch_positive G) δ (frame E)) I (Erdos366.ShadowGate.slack G) (cap t G)
      t (fun a => leaf_map (ds a)) a₀ Finset.univ B j b z ∧
    y = outputs (table (batch_positive G) δ (frame E)) z

theorem make_packets (ds : K → Erdos366.TwoCuts.Leaves E G tag A)
    (δ : 𝓞 E) (hg : 4 ≤ Real.log G) (ht : Ordered I t) (tagged : labels tag t) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (B : Env Y)
      (j : Y → X) (b : Family Y) (y : Y → K → Extension (batch G) δ),
      Formed ds δ I t B j b y := by
  have hS : 1 ≤ Erdos366.ShadowGate.slack G := one_le_pow₀ (show 1 ≤ Real.log G by linarith only [hg])
  have hH : 0 ≤ cap t G := by unfold cap marker; positivity
  obtain ⟨a₀,hx⟩ := all_inputs ds tagged
  obtain ⟨Y,fy,ny,B,j,b,z,h⟩ :=
    build_all E (table (batch_positive G) δ (frame E)) hS hH ht hx Finset.univ
  exact ⟨Y,fy,ny,B,j,b,_,a₀,z,h,rfl⟩

variable {ds : K → Erdos366.TwoCuts.Leaves E G tag A}

theorem side_of_formed (h : Formed ds δ I t B j b y) :
    Side ds (batch_positive G) δ I t B j b y := by
  obtain ⟨a₀,z,h,rfl⟩ := h
  refine ⟨h.1,family_prices h,?_⟩
  intro v κ L
  obtain ⟨p,q⟩ := h.2.2.2.2 L
  refine ⟨p,fun a => q a (Finset.mem_univ a) (marker G) ?_⟩
  unfold cap
  rw [mul_comm (marker G)]
  exact le_mul_of_one_le_left (by unfold marker; positivity) (by norm_num)

/-- The entire installed body survives the extra base context exactly. -/
theorem body_at (h : Formed ds δ I t B j b y) {κ : ℝ} (L : ScaledModel v κ) (i : L.ι) :
    (Erdos366.TwoCuts.actual L B b).b i = b (L.series.lab i) := by
  obtain ⟨_,_,r,_⟩ := h
  exact actual_body L B r.2.1 i

theorem account_of_formed (h : Formed ds δ I t B j b y) :
    Account B b (overhead E K t G) := by
  obtain ⟨_,_,r,_⟩ := h
  exact r.2.2.1

end
end Erdos366.SourceCost
