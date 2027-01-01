import CO11Signal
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

/-- The new and old shadows may have different projection paths. Equality
of their old coordinates is only required on the ultrafilter. -/
theorem change_signal {a : K} (old : LeafData E G tag Γ)
    (new : LeafData E G tag (Γ.prod (zeroDigits L.series K (batch G) tag
      (fun l => Residue (m l))))) (ex : Expanded m a old new)
    {j : ∀ i, Q i → P i} {k : ∀ i, Q i → P i × Box K (batch G) (fun l => Residue (m l))}
    (eq : ∀ᶠ i in L.U, ∀ w, j i w = (k i w).1)
    (tap : Δ.At (X := fun _ => Box K (batch G) (fun l => Residue (m l)))
      (fun _ => up (marker G)) (fun i w => (k i w).2))
    (hb : 0 < batch G) (δ : 𝓞 E) (l : β) :
    let B := table hb δ (frame E)
    Δ.At (X := fun _ => Extension (batch G) δ) (fun _ => up (marker G))
      (fun i w => signals B new l i (k i w) -
        base (batch G) δ (m l).value * signals B old l i (j i w)) := by
  intro B
  let dig := fun d : Box K (batch G) (fun l => Residue (m l)) =>
    fun u => representative (m l) (d a l u)
  apply (tap.map fun _ d => vector (batch G) δ ((old.M l).mulVec (dig d))).congr
  filter_upwards [eq] with i hi
  funext w
  have fix : (new.f i (k i w) l).val =
      (m l).value • (old.f i (j i w) l).val + dig (k i w).2 := by
    funext u
    rw [hi w]
    exact ex.2.2 i _ l u
  dsimp only [B]
  rw [signal_value new,signal_value old,fix,ex.1,vector_affine,add_sub_cancel_left]


end
end Erdos366.LinearGate
