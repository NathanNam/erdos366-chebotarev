import CT11Side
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

open Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.ImageGate
open Module Erdos366.LinearGate Erdos366.DigitPrice Erdos366.ReturnGate
open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.ShadowHeight
open Erdos366.WidthRange Erdos366.RawPacket Erdos366.RingGate
set_option maxHeartbeats 10500000
set_option maxRecDepth 11500

/-- The four size requirements used at the common extension. -/
def Adequate (E : Type) [Field E] [NumberField E] (D G n : ℕ) (C : ℝ) : Prop :=
  Erdos366.ShadowGate.Ready D (finrank ℚ E) G C ∧
  (∀ q : ℕ, q.Prime → ∀ M : ℝ, 0 < M →
    M * marker G < M * Real.exp ((G:ℝ)/2) * Real.log q) ∧
  (G:ℝ)^(4*n) * Real.exp (-(G:ℝ)/2) ≤ 1/(G:ℝ)^C ∧
  testTop G ≤ marker G ∧ ∀ k : ℕ, k ≤ D → testTop G * 3^k < marker G

theorem adequate_eventually (E : Type) [Field E] [NumberField E] (D n : ℕ) (C : ℝ) :
    ∀ᶠ G in atTop, Adequate E D G n C := by
  filter_upwards [Erdos366.ShadowGate.ready_eventually D (finrank ℚ E) C,
    Erdos366.SplitDigits.early,Erdos366.RestoreGate.fast C n,
    Erdos366.LinearGate.deep D] with G hg q r s
  exact ⟨hg,q,r,s⟩

theorem coord_card (E : Type) [Field E] [NumberField E] (G : ℕ) :
    Fintype.card (Coord E G) = batch G * finrank ℚ E := by
  change Fintype.card (Fin (batch G) × Index E) = _
  rw [Fintype.card_prod,Fintype.card_fin]
  exact congrArg (batch G * ·)
    ((finrank_eq_card_chooseBasisIndex ℤ (𝓞 E)).symm.trans (RingOfIntegers.rank E))

end
end Erdos366.PacketFamily
