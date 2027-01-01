import CO11Change
import CO11Literal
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



open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.DigitPrice
variable {E : Type} [Field E] [NumberField E] {β K : Type} [Fintype β] [Fintype K]
    {G : ℕ} {tag : β → Sector} {m : β → Multiplier E}
    {v₀ : FinPlace E} {ξ : ℝ} {L : ScaledModel v₀ ξ} 
    {P Q : L.ι → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx L.series P} {Δ : Ctx L.series Q}
    {δ : 𝓞 E} {I : Sector} {t : Tree β Unit}

theorem packet_difference {a : K} (old : LeafData E G tag Γ)
    (new : LeafData E G tag (Γ.prod (zeroDigits L.series K (batch G) tag
      (fun l => Residue (m l))))) (ex : Expanded m a old new)
    {j : ∀ i, Q i → P i} {k : ∀ i, Q i → P i × Box K (batch G) (fun l => Residue (m l))}
    (ej : Γ.Ext Δ j)
    (ek : (Γ.prod (zeroDigits L.series K (batch G) tag
      (fun l => Residue (m l)))).Ext Δ k)
    (eq : ∀ᶠ i in L.U, ∀ w, j i w = (k i w).1)
    (tap : Δ.At (X := fun _ => Box K (batch G) (fun l => Residue (m l)))
      (fun _ => up (marker G)) (fun i w => (k i w).2))
    (hb : 0 < batch G) (δ : 𝓞 E) (lab : labels tag t) (ht : Ordered I t)
    {co : L.ι → ℝ} (hd : Tendsto co (L.U : Filter L.ι) atTop)
    {y z : ∀ i, Q i → Extension (batch G) δ} {h r : ℝ}
    (oy : Shadow Δ I (fun n i => signals (table hb δ (frame E)) old n i ∘ j i) t h y)
    (nz : Shadow Δ I (fun n i => signals (table hb δ (frame E)) new n i ∘ k i) t h z)
    (hr : 0 ≤ r) (rh : r ≤ h) (bd : r*3^depth t ≤ marker G) :
    Δ.At (X := fun _ => Extension (batch G) δ) (fun _ => up r)
      (fun i b => z i b - weight (fun l => (m l).value) t • y i b) := by
  let p := fun l => (m l).value
  have dif := literal (table hb δ (frame E)) hd (base (batch G) δ ∘ p) ht
    (signal_stocks old ej hb δ lab) (signal_stocks new ek hb δ lab)
    (change_signal old new ex eq tap hb δ) oy nz hr rh bd
  rw [weight_map] at dif
  simp only [Algebra.smul_def]
  exact dif


end
end Erdos366.LinearGate
