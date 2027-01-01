import CE76Common
namespace Erdos366.OmitGate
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

/-- All omitted-output comparisons for one chosen selection. The left
price sees every installed packet, the right price only the selection. -/
def Comparisons (Γ : Ctx T P) (I : Sector) (z : ∀ a, β → ∀ i, P i → R a)
    (t : Tree β Unit) (L e G : ℕ) (s : ℝ)
    (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (y : ∀ a i, Q i → R a)
    (σ : ρ → κ) (Ξ : Ctx T D) (k : ∀ i, D i → P i) (v : ∀ b i, D i → R (σ b)) : Prop :=
  ∀ {F : κ → α → Type} [∀ a i, Finite (F a i)] [∀ a i, Ring (F a i)]
    (φ : ∀ a i, R a →+* F a i)
    {V : ρ → α → Type} [∀ b i, Finite (V b i)] [∀ b i, Ring (V b i)]
    (ψ : ∀ b i, F (σ b) i →+* V b i) (h : ℝ), 0 ≤ h → h ≤ s*marker G →
    ∀ q : Schedule T P (Fibre V) (rootSector t) h,
      let z' : β → ∀ i, P i → Fibre F i := fun n i x a => φ a i (z a n i x)
      let z'' : β → ∀ i, P i → Fibre V i := fun n i => pick σ ψ i ∘ z' n i
      let w : ∀ i, Q i → Fibre F i := fun i x a => φ a i (y a i x)
      let w' : ∀ i, D i → Fibre V i := fun i x b => ψ b i (φ (σ b) i (v b i x))
      let q' := route (pick σ ψ) q
      let a := joint q' Δ j w
      let b := joint q Ξ k w'
      let S := s * (batch G : ℝ) * (rootSector t).mass
      (∃ r, (∀ r', Separate Γ I z' t q' r' ↔ r' = r) ∧
        (∀ r', Separate Γ I z'' t q r' ↔ r' = r) ∧
        Near L e G (Fintype.card κ) S a r ∧ Near L e G (Fintype.card ρ) S b r) ∧
      Removal L e G (Fintype.card κ) (Fintype.card ρ) S (a-b)

theorem compare_families [Nonempty ρ]
    {U : ∀ a, Set (R a)} (ht : Ordered I t)
    (hs : 0 ≤ s * (batch G : ℝ) * (rootSector t).mass)
    (a : Installed Γ I z t L e G s U Δ j y) (σ : ρ → κ)
    {k : ∀ i, D i → P i} {v : ∀ b i, D i → R (σ b)}
    {U' : ∀ b, Set (R (σ b))}
    (b : Installed (R := fun b => R (σ b)) Γ I (fun b => z (σ b)) t L e G s U' Ξ k v) :
    Comparisons Γ I z t L e G s Δ j y σ Ξ k v := by
  intro F _ _ φ V _ _ ψ h ha hh q z' z'' w w' q' x x' S
  have h₁ := a.2.2 φ h ha hh q'
  have h₂ := b.2.2 (fun b i => (ψ b i).comp (φ (σ b) i)) h ha hh q
  exact common (z := z') (q := q) ht Fintype.card_pos hs σ ψ h₁ h₂

end
end Erdos366.OmitGate
