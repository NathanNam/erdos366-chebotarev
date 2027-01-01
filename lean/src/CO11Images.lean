import CO11Packet
import CO11Recover
import CO11Depth
namespace Erdos366.LinearGate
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
open Erdos366.RemovalGate



open Erdos366.RegisterGate
open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.DigitPrice
variable {E : Type} [Field E] [NumberField E] {β K : Type} [Fintype β] [Fintype K]
    {G : ℕ} {tag : β → Sector} {m : β → Multiplier E}
    {v₀ : FinPlace E} {ξ : ℝ} {L : ScaledModel v₀ ξ} 
    {P Q : L.ι → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx L.series P} {Δ : Ctx L.series Q}
    {δ : 𝓞 E} {I : Sector} {t : Tree β Unit}
variable {R : List (Entry β E)} {M ε : ℝ} {c : β → ℝ}

/-- The old and enlarged alphabets can differ, and the two shadow
evaluations need only agree on the base. Only enlarged readings enter the premise. -/
def Images (L : ScaledModel v₀ ξ) {P Q : L.ι → Type} [∀ i, Finite (P i)]
    [∀ i, Nonempty (P i)] [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    (Γ : Ctx L.series P) (Δ : Ctx L.series Q) (K : Type) [Fintype K]
    (G : ℕ) (tag : β → Sector) (t : Tree β Unit)
    (m : β → Multiplier E) (δ : 𝓞 E)
    (new : K → LeafData E G tag (Γ.prod (zeroDigits L.series K (batch G) tag
      (fun l => Residue (m l)))))
    (k : ∀ i, Q i → P i × Box K (batch G) (fun l => Residue (m l)))
    (y z : K → ∀ i, Q i → Extension (batch G) δ)
    (R : List (Entry β E)) (c : β → ℝ) (ε h : ℝ) :=
  ∀ {D : L.ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    (Ω : Ctx L.series D) (f : ∀ i, D i → Q i), Δ.Ext Ω f →
    ∀ (R₀ : K → List (Entry β E)) (order : List K), (∀ a, a ∈ order) →
    (∀ b ∈ schedule L new c ε R₀ R order,
      Ω.Supplies b.probe (fun i => b.port i ∘ k i ∘ f i)) →
    ∀ H : ℝ, 0 ≤ H → H ≤ testTop G → H ≤ h →
      Recovers Ω v₀.resPrime.val (weight (fun l => (m l).value) t) H
        (fun i w a => y a i (f i w)) (fun i w a => z a i (f i w))

open Erdos366.BatchGate
omit [Fintype β] in
theorem prime_factor (step : Step v₀ ξ G R c ε M m) (l : β) :
    (m l).value ∣ (v₀.resPrime.val : 𝓞 E) := by
  apply Ideal.mem_span_singleton.mp
  apply (SplitDigits.kernel step.1 (step.2.2.2.2.2.1 l) _).mpr
  intro g _
  apply (coord_zero step.1 (over v₀) g _).mp
  rw [map_natCast,ZMod.natCast_self]


end
end Erdos366.LinearGate
