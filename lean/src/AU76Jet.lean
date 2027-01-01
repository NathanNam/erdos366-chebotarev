import AU76Probe
import OAI.NumberTheory.Beal.JetBounds.Jet

namespace Erdos366.Projection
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

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
    {G : α → Type} [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i} {I J : Sector} {h a : ℝ}

open OAI.NumberTheory.Beal.Jets

/-- A representative of a bounded probe is admissible with its actual
sector bound. There is no requirement of constancy in the site index. -/
def fromCeil {F : α → Type} [∀ i, Finite (F i)] [∀ i, AddCommGroup (F i)]
    (ψ : ∀ i, G i →+ F i) (B : BProbe T J F) (hb : B.Ceil h) : Test T G J h :=
  ⟨F,ψ,Internal.Probe.rep B.raw,(Internal.Probe.mk_rep B.raw).le.trans hb⟩

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p}
    {C : Prism p K} (L : Frame T C b) (J : Sector)

def frameRead (s : Slot p K) (n : ℕ) {g : Strip b} (hg : g.Ceil h)
    (ψ : ∀ i, G i →+ L.X i) : Test T G J h :=
  fromCeil ψ (L.jet J s n g) (L.ceil_jet J s n hg)

theorem frame_price (s : Slot p K) (n : ℕ) {g : Strip b} (hg : g.Ceil h)
    (ψ : ∀ i, G i →+ L.X i) (tx : Γ.Typed J x) (ty : Γ.Typed J y)
    (hx : (canonical Γ).At (up h) (port Γ x - port Γ y)) :
    EqualPrice Γ
      ⟨L.X,Internal.Probe.rep (L.jet J s n g).raw,fun i => ψ i ∘ x i⟩
      ⟨L.X,Internal.Probe.rep (L.jet J s n g).raw,fun i => ψ i ∘ y i⟩ :=
  project_price (frameRead L J s n hg ψ) tx ty hx

end
end Erdos366.Projection
