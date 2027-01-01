import CX11Fixed

namespace Erdos366.SourceCost
open Erdos366.DigitLifts

noncomputable section
open Erdos366.PacketCosts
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

open Module Erdos366.LinearGate Erdos366.DigitPrice Erdos366.ReturnGate
open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.ShadowHeight
open Erdos366.WidthRange Erdos366.RawPacket Erdos366.RingGate
set_option maxHeartbeats 10500000
set_option maxRecDepth 11500
open Erdos366.RawPacket Erdos366.ShadowField Erdos366.ShadowProduct
open Erdos366.RingGate Erdos366.ImageGate

open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate Erdos366.BillIdentity
open Erdos366.PacketFamily

open Erdos366.MarkerFee

open OAI.NumberTheory.Beal.Profile
open Erdos366.FreshGate (raw)
open scoped NumberField

variable (E : Type) [Field E] [NumberField E]

/-- Allowed output types in the source. The finite branch records its
rational support. The actual test maps must still be integral-linear. -/
def Output (S : Set ℕ) (V : Type) [AddCommGroup V] : Prop :=
  Nonempty (V ≃+ 𝓞 E) ∨
    (Finite V ∧ ∀ q : ℕ, q.Prime → q ∣ Nat.card V → q ∈ S)

omit [NumberField E] in
theorem output_literal (S : Set ℕ) : Output E S (𝓞 E) :=
  .inl ⟨AddEquiv.refl _⟩

omit [NumberField E] in
theorem output_finite (S : Set ℕ) (V : Type) [AddCommGroup V] [Finite V]
    (h : ∀ q : ℕ, q.Prime → q ∣ Nat.card V → q ∈ S) : Output E S V :=
  .inr ⟨inferInstance,h⟩

variable {E} {V : Type} [AddCommGroup V] {S : Set ℕ}

theorem output_admits (h : Output E S V) : Admits V := by
  rcases h with he|⟨hf,_⟩
  · obtain ⟨e⟩ := he
    exact .inr ⟨Index E,inferInstance,⟨e.trans (frame E).symm⟩⟩
  · exact .inl hf

theorem output_allowed (h : Output E S V) {p : ℕ} (hp : p.Prime) (outside : p ∉ S) :
    Allowed p V := by
  rcases h with he|⟨hf,support⟩
  · obtain ⟨e⟩ := he
    intro x y eq
    apply e.injective
    apply literal_target (O := 𝓞 E) hp.pos
    simpa only [map_nsmul] using congrArg e eq
  · exact finite_target (hp.coprime_iff_not_dvd.mpr fun dvd => outside (support p hp dvd)).symm

end
end Erdos366.SourceCost
