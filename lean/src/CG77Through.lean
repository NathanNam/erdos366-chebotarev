import CG77World
namespace Erdos366.PortGate
open Erdos366.OmitGate
open Erdos366.MixedGate
open Erdos366.Projection Erdos366.RegisterGate
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Erdos366.RawPacket Erdos366.LeafScale Erdos366.ShadowAngles Erdos366.ShadowGate
open Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.FiniteShadow Erdos366.MomentProof
open Erdos366.BillGate
set_option maxRecDepth 7000
open Erdos366.ImageGate
open OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation (Chart)
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
variable {β : Type} {t : Tree β Unit} {I : Sector} {h : ℝ} {R : Type} [Ring R]
    {U : Set R} {z : β → ∀ i, P i → R} {x : ∀ i, P i → R}
theorem comparison_of_matches {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {m : Unit → ∀ i, G i →+ G i →+ G i} {z : β → ∀ i, P i → G i}
    {x : ∀ i, P i → G i}
    (ht : Ordered I t) (hz : Stocks Γ z t) (hh : 0 ≤ h)
    (ty : Γ.Typed (rootSector t) x) (hm : Matches Γ I m z t h x) :
    Comparison (canonical Γ) I m (fun n => port Γ (z n)) t (port Γ x) h := by
  obtain ⟨v,rv,_⟩ := Erdos366.QuotientTerm.realize hd ht (available hz) m
  exact ⟨⟨v,rv⟩,fun _ r => of_matches hd ht hz hh ty hm r,
    fun _ _ r r' => independent ht (available hz) r r'⟩

/-- It suffices to supply reduced leaf stocks. The requested comparisons
run over all finite reductions and all realizations in the canonical world. -/
theorem realized_through {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (ht : Ordered I t) (hh : 0 ≤ h)
    (stock : ∀ {F : α → Type} [∀ i, Finite (F i)] [∀ i, Ring (F i)]
      (φ : ∀ i, R →+* F i), Stocks Γ (fun n i => φ i ∘ z n i) t)
    (r : Realized Γ I z t h U x) :
    Through (canonical Γ) I t (fun n => port Γ (z n)) (port Γ x) h := by
  intro F _ _ φ
  have ty : Γ.Typed (rootSector t) (fun i => φ i ∘ x i) := by
    filter_upwards [r.1] with i a
    intro b c e
    exact congrArg (φ i) (a e)
  exact comparison_of_matches hd ht (stock φ) hh ty (r.2.2.2 φ h hh le_rfl)

end
end Erdos366.PortGate
