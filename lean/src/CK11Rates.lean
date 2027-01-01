import CK11Charge
namespace Erdos366.RemovalGate
noncomputable section
open Erdos366.DriftGate Erdos366.LiteralGate Erdos366.Precision106
open Erdos366.Decay105
open Filter Real Erdos366.AlignGate Erdos366.Length105
open Erdos366.BillGate

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 7500
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open Filter Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.Literal
open Erdos366.FiniteShadow Erdos366.MomentProof
open NumberField Module
open scoped Classical Topology


open Erdos366.TapPrice Erdos366.Projection
open Erdos366.ImageGate Erdos366.SameGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.SameGate

open Erdos366.RingGate Erdos366.ShadowHeight

open Erdos366.DigitMotion (letters)
open Erdos366.JointGate (Aligned)
open Erdos366.SiteGate (Shape offset levels)
open Erdos366.AgreeGate (penalty)
open OAI.NumberTheory.Transcendence.Arith WindowPrice
open Erdos366.WidthRange Erdos366.RingGate
open Erdos366.BatchGate (PrimeSet Places Split lengths)
open Erdos366.MixedGate
open Erdos366.DualGate Erdos366.ReadingGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {j : ∀ i, Q i → P i}
    {κ β : Type} [Fintype κ] [Nonempty κ] {t : Tree β Unit}
    {G D : ℕ} {s C : ℝ}

def Rate (κ : Type) [Fintype κ] (t : Tree β Unit) (G : ℕ) (s C : ℝ)
    (z : Asymptotic u) :=
  let size := (Fintype.card κ : ℝ) * s * (batch G : ℝ) * (rootSector t).mass
  |z| ≤ Asymptotic.const u (size * (G:ℝ)^(-C)) ∧
  (0 < s → z = Asymptotic.const u (Asymptotic.st z) ∧
    |Asymptotic.st z / size| ≤ (G:ℝ)^(-C))

/-- The quantification starts after the common assignment is fixed.
Each difference is formed before taking a standard part. -/
def Charges (κ : Type) [Fintype κ] (t : Tree β Unit) (G : ℕ) (s C : ℝ)
    (Γ : Ctx T P) (Δ : Ctx T Q) (j : ∀ i, Q i → P i) :=
  (∀ q : List (Request T P), Rate κ t G s C
    (sequential q Δ j - sequential q Γ (fun _ => id))) ∧
  (∀ {q : List (Reading Γ)} {b c : Asymptotic u},
    Bill q Γ (fun _ => id) b → Bill q Δ j c → Rate κ t G s C (c-b)) ∧
  ∀ {Λ X : Type} [AddCommGroup X] {A : Λ → α → Type} [∀ l i, AddCommGroup (A l i)]
    (g : ∀ l i, X →+ A l i), (∀ l i, Admits (A l i)) →
    ∀ (x : ∀ i, P i → X) {h : ℝ} (d : Λ → ℝ), (∀ l, d l ≤ h) →
    ∀ q : List (Request T P ⊕ Λ), Rate κ t G s C
      (billOf T g d q Δ j (fun i => x i ∘ j i) - billOf T g d q Γ (fun _ => id) x)

theorem charges {ι : Type} [Fintype ι] {e : ℕ} (he : 0 < e) (hb : 0 < batch G)
    (hd : depth t ≤ D) (hj : Centered (radius G) (rootSector t))
    (hk : Fintype.card ι = batch G * e) (hs : 0 ≤ s) (ready : Ready D e G C)
    (p : Chain Γ Δ j (∑ _a : κ, Erdos366.BaseChange.error u ι t (fun _ => s)
      (cap t G) (slack G))) :
    Charges κ t G s C Γ Δ j := by
  have rate {z : Asymptotic u} (b : |z| ≤ ∑ _a : κ, Erdos366.BaseChange.error u ι t
      (fun _ => s) (cap t G) (slack G)) : Rate κ t G s C z :=
    average (ι := fun _ : κ => ι) he hb hd hj (fun _ => hk) hs ready b
  refine ⟨fun q => rate (old_list p q),fun x y => rate (read_chain p x y),?_⟩
  intro Λ X _ A _ g ok x h d hd' q
  exact rate (form_list p (rootSector t) g ok x d hd' q)
end
end Erdos366.RemovalGate
