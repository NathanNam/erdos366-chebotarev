import BD78Heat

namespace Erdos366.DoubleGate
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
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.Projection
open Erdos366.SharedEval Erdos366.GuardShift Erdos366.MatchCarry Erdos366.GateHeat
open Erdos366.GateExpansion
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I B J : Sector} {V : Type} {v : V} {d : Fin 3 → V → ℕ}
    {k : ℕ} {K D ε ρ h Z s : ℝ} {c : Fin 3 → ℝ} {tag : Fin 3 → Sector}
    {R : α → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    {t : ∀ i, R i} {q : ∀ i, R i →+* F i}

variable {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
    {X Y N : α → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, Finite (N i)] [∀ i, AddCommGroup (N i)]
    {r r' : ∀ i, P i → X i} {b : ∀ i, P i → Y i}

theorem via_map (hb : B ≤ I) (p : Follows Γ I B r r') (g : ∀ i, X i →+ Y i) :
    Follows Γ I B (fun i => g i ∘ r i) (fun i => g i ∘ r' i) := by
  constructor
  · refine ⟨?_,p.1.2.map (fun i => g i)⟩
    filter_upwards [p.1.1] with i hi
    intro v w h
    exact congrArg (g i) (hi h)
  · intro Q _ _ Δ j hj
    exact map_fragment hb g (p.2 hj)

omit [∀ i, Finite (X i)] [∀ i, Finite (Y i)] [∀ i, Finite (N i)]
  [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (N i)] in
theorem combine (hb : B ≤ I) (hr : Floor Γ B r) (hy : Floor Γ I b)
    (g : ∀ i, X i → Y i → N i) :
    Floor Γ I (fun i p => g i (r i p) (b i p)) := by
  constructor
  · filter_upwards [hr.1,hy.1] with i a c
    intro v w h
    exact congrArg₂ (g i) (a.mono hb h) (c h)
  · exact (hr.2.pair hy.2).map (fun i v => g i v.1 v.2)

end
end Erdos366.DoubleGate
