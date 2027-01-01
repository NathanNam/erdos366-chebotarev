import AY78Secant


namespace Erdos366.GuardShift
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
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection
open Erdos366.SharedEval

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ Δ Ξ : Ctx T P} {Λ : Ctx T Q} {Ω : Ctx T D}
    {t : ℝ}
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {x y : ∀ i, P i → G i} {I J : Sector} {s : ℝ}

def rise {α : Type} (s : ℝ) : α → Plane := fun _ => up s

omit [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)] in
theorem floor_up (h : Floor Γ J x) (hs : 0 ≤ s) :
    Floor (Γ.shift (rise s)) J x := by
  refine ⟨h.1,Ctx.at_shift.mpr (h.2.cool ?_)⟩
  exact .of_forall fun i r => by simp [rise,hs]

theorem probe_up {R : Internal.Probe T I G} (hx : Γ.Typed I x)
    (h : Γ.Supplies R.rep x) (hs : 0 ≤ s) :
    (Γ.shift (rise s)).Supplies R.rep x := by
  let B := Γ.shift (rise s)
  have a : (canonical B).Has (Internal.Probe.mk I (R.rep.shift (rise s))) (port B x) :=
    Internal.World.has_mk.mpr ⟨Internal.World.generic_typed (Γ := B) (x := x) hx,
      (Internal.World.generic_supplies (Γ := B) (x := x)).mpr (Ctx.supplies_shift.mpr h)⟩
  rw [Internal.Probe.mk_shift,Internal.Probe.mk_rep] at a
  have b : R ≤ R.shiftSeq (rise s) := by
    have v := Internal.Probe.shiftSeq_mono R (a := 0) (b := rise s)
      (.of_forall fun i r _ => by simp [rise,hs])
    simpa only [Internal.Probe.shiftSeq_zero] using v
  exact (Internal.World.generic_supplies (Γ := B) (x := x)).mp
    (Internal.World.has_iff.mp (a.mono b)).2

end
end Erdos366.GuardShift
