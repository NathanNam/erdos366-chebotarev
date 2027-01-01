import CE76Rates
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
variable {κ ρ β : Type} [Fintype κ] [Finite ρ]
    {F : κ → α → Type} [∀ a i, Finite (F a i)] [∀ a i, Ring (F a i)]
    {V : ρ → α → Type} [∀ b i, Finite (V b i)] [∀ b i, Ring (V b i)]
    {I : Sector} {t : Tree β Unit} {h : ℝ}

variable {R : κ → Type} [∀ a, Ring (R a)]

def Priced (Γ : Ctx T P) (I : Sector) (z : β → ∀ i, P i → Fibre F i)
    (t : Tree β Unit) (q : Schedule T P (Fibre F) (rootSector t) h)
    (L e G m : ℕ) (S : ℝ) (x : Asymptotic u) : Prop :=
  ∃ r, (∀ r', Separate Γ I z t q r' ↔ r' = r) ∧ Near L e G m S x r

/-- Information retained from one application of the finite-family theorem. -/
def Installed (Γ : Ctx T P) (I : Sector) (z : ∀ a, β → ∀ i, P i → R a)
    (t : Tree β Unit) (D e G : ℕ) (s : ℝ) (U : ∀ a, Set (R a))
    (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (y : ∀ a i, Q i → R a) : Prop :=
  Γ.Ext Δ j ∧
  (∀ a, Realized Δ I (fun n i => z a n i ∘ j i) t (s*marker G) (U a) (y a)) ∧
  ∀ {F : κ → α → Type} [∀ a i, Finite (F a i)] [∀ a i, Ring (F a i)]
    (φ : ∀ a i, R a →+* F a i) (h : ℝ), 0 ≤ h → h ≤ s*marker G →
    ∀ q : Schedule T P (Fibre F) (rootSector t) h,
      let z' : β → ∀ i, P i → Fibre F i := fun n i x a => φ a i (z a n i x)
      let w : ∀ i, Q i → Fibre F i := fun i x a => φ a i (y a i x)
      Priced Γ I z' t q D e G (Fintype.card κ)
        (s * (batch G : ℝ) * (rootSector t).mass) (joint q Δ j w)


end
end Erdos366.OmitGate
