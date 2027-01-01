import CT11Letters
import CT11Family
import CT11Bound
namespace Erdos366.PacketFamily
noncomputable section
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

open Erdos366.RawPacket Erdos366.ShadowField Erdos366.ShadowProduct
open Erdos366.RingGate Erdos366.ImageGate
variable {E : Type} [Field E] [NumberField E] {G : ℕ}
    {β K X : Type} [Fintype β] {tag : β → Sector} {A : Env X} {t : Tree β Unit}
variable [Fintype X] [Nonempty X] [Fintype K] {I : Sector}
    {Y : Type} [Fintype Y] [Nonempty Y] {B : Env Y}
    {j : Y → X} {b : Family Y} {δ : 𝓞 E} {hb : 0 < batch G}

abbrev Coord (E : Type) [Field E] [NumberField E] (G : ℕ) :=
  Fin (batch G) × Index E

def overhead (E K : Type) [Field E] [NumberField E] [Fintype K]
    (t : Tree β Unit) (G : ℕ) :=
  ∑ _a : K, expense (Coord E G) t (cap t G) (slack G)

def budget (K : Type) [Fintype K] (t : Tree β Unit) (G : ℕ)
    {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) :=
  ∑ _a : K, Erdos366.BaseChange.error L.U (Coord E G) t (fun _ => 1) (cap t G) (slack G)

/-- Price, replay and all arithmetic signals for the same fixed family. -/
def Side (ds : K → Erdos366.TwoCuts.Leaves E G tag A)
    (hb : 0 < batch G) (δ : 𝓞 E) (I : Sector) (t : Tree β Unit)
    (B : Env Y) (j : Y → X) (b : Family Y) (y : Y → K → Extension (batch G) δ) :=
  B.Local A j ∧
  Prices E B b (rootSector t) y (overhead E K t G) ∧
  ∀ {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ),
    Replay (Ctx.base L.series (fun _ => A)) (actual L B b) (fun _ => j) (budget K t G L) ∧
    ∀ a, Shadow (actual L B b) I
      (fun n _ => table hb δ (frame E) ∘ leaf_map (ds a) n ∘ j)
      t (marker G) (fun _ w => y w a)

theorem build_side (ds : K → Erdos366.TwoCuts.Leaves E G tag A)
    (hb : 0 < batch G) (δ : 𝓞 E) (hg : 4 ≤ Real.log G) (ht : Ordered I t)
    (tagged : labels tag t) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (B : Env Y)
      (j : Y → X) (b : Family Y) (y : Y → K → Extension (batch G) δ),
      Side ds hb δ I t B j b y := by
  have hS : 1 ≤ slack G := one_le_pow₀ (show 1 ≤ Real.log G by linarith only [hg])
  have hH : 0 ≤ cap t G := by unfold cap marker; positivity
  obtain ⟨a₀,hx⟩ := all_inputs ds tagged
  obtain ⟨Y,fy,ny,B,j,b,z,h⟩ :=
    build_all E (table hb δ (frame E)) hS hH ht hx Finset.univ
  refine ⟨Y,fy,ny,B,j,b,_,h.1,family_prices h,?_⟩
  intro v κ L
  obtain ⟨p,q⟩ := h.2.2.2.2 L
  refine ⟨p,fun a => q a (Finset.mem_univ a) (marker G) ?_⟩
  unfold cap
  rw [mul_comm (marker G)]
  exact le_mul_of_one_le_left (by unfold marker; positivity) (by norm_num)

end
end Erdos366.PacketFamily
