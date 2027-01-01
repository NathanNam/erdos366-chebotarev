import CE76Final
namespace Erdos366.DualGate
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
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
variable {κ ρ β : Type} [Fintype κ] [Fintype ρ]
    {R : κ → Type} [∀ a, Ring (R a)] {I : Sector} {t : Tree β Unit}
    {L e G : ℕ} {s : ℝ}
    {z : ∀ a, β → ∀ i, P i → R a} {y : ∀ a i, Q i → R a}
    {σ : ρ → κ} {k : ∀ i, D i → P i} {v : ∀ b i, D i → R (σ b)}

/-- The two inputs to this comparison are just the selected local values,
one read on the large installation, the other on the small one. -/
theorem common_sheet (hc : Comparisons Γ I z t L e G s Δ j y σ Ξ k v)
    {F : κ → α → Type} [∀ a i, Finite (F a i)] [∀ a i, Ring (F a i)]
    (φ : ∀ a i, R a →+* F a i) {h : ℝ} (hp : 0 ≤ h) (hh : h ≤ s*marker G)
    (q : Schedule T P (fun i => ∀ b, F (σ b) i) (rootSector t) h) :
    Removal L e G (Fintype.card κ) (Fintype.card ρ) (s*(batch G : ℝ)*(rootSector t).mass)
      (joint q Δ j (fun i c b => φ (σ b) i (y (σ b) i c)) -
       joint q Ξ k (fun i d b => φ (σ b) i (v b i d))) := by
  have r := (hc φ (V := fun b => F (σ b)) (fun b i => RingHom.id (F (σ b) i)) h hp hh q).2
  rw [joint_via] at r
  exact r

end
end Erdos366.DualGate
