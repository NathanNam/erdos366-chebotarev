import CE76Budget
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
variable {α : Type} {u : Ultrafilter α} {m n D e G : ℕ} {S : ℝ}
    {x y r : Asymptotic u}

def Near (D e G m : ℕ) (S : ℝ) (x r : Asymptotic u) : Prop :=
  ∀ C : ℝ, Ready D e G C → |x-r| ≤ Asymptotic.const u ((m:ℝ)*S*(G:ℝ)^(-C))

/-- The comparison at the original and the one-power-higher cutoffs. -/
def Removal (D e G m n : ℕ) (S : ℝ) (z : Asymptotic u) : Prop :=
  (∀ C : ℝ, Ready D e G C → |z| ≤ Asymptotic.const u (((m:ℝ)+n)*S*(G:ℝ)^(-C))) ∧
  (m ≤ 2*n → ∀ C : ℝ, Ready D e G (C+1) →
    |z| ≤ Asymptotic.const u ((n:ℝ)*S*(G:ℝ)^(-C)) ∧
    (0 < S → z = Asymptotic.const u (Asymptotic.st z) ∧
      |Asymptotic.st z / ((n:ℝ)*S)| ≤ (G:ℝ)^(-C)))

theorem removal (hn : 0 < n) (hs : 0 ≤ S)
    (a : Near D e G m S x r) (b : Near D e G n S y r) :
    Removal D e G m n S (x-y) := by
  have both := fun C h => join_bounds (a C h) (b C h)
  refine ⟨both,fun hm C ready => ?_⟩
  have bound := (both (C+1) ready).trans
    (Asymptotic.const_le.mpr (absorb (C := C) ready.1 hm hs))
  exact ⟨bound,fun pos => divide (by positivity) bound⟩

end
end Erdos366.OmitGate
