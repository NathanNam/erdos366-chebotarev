import CS11Install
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

variable {β δ ι K : Type} [Fintype ι] [Fintype K] {D e G : ℕ} {a : ℝ} {t : Tree β δ}

/-- The error can be summed before division by the common normalizer.
The estimate holds for arbitrary maps mixing the output coordinates. -/
theorem total_bound (K : Type) [Fintype K] (he : 0 < e)
    (h : Erdos366.ShadowGate.Ready D e G a) (hd : depth t ≤ D)
    (hj : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector t))
    (hk : Fintype.card ι = batch G * e) :
    (∑ _k : K, expense ι t (cap t G) (slack G)) ≤
      ((Fintype.card K:ℝ) * batch G * (rootSector t).mass) * ((G:ℝ)^(-a)/4) := by
  have q := tree_bound he h hd hj hk
  calc
    _ ≤ ∑ _k : K, (batch G * (rootSector t).mass * (G:ℝ)^(-a)/4) :=
      Finset.sum_le_sum fun _ _ => q
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

/-- One comparison on each side gives the one-sided error needed
by approx_cold. There is no charge per mixed observation. -/
theorem paired_error {w w' c c' U r s : ℝ}
    (old : |w - c| ≤ s) (new : |w' - c'| ≤ s) (cap : s ≤ U * (r / 4)) :
    c - c' ≤ w - w' + U * (r / 2) := by
  linarith only [(abs_le.mp old).1,(abs_le.mp new).2,cap]

end
end Erdos366.PacketFamily
