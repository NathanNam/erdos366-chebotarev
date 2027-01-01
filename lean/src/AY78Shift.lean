import AY78Aligned


namespace Erdos366.SharedEval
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

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ Δ Ξ : Ctx T P} {Λ : Ctx T Q} {Ω : Ctx T D}
    {t : ℝ}

theorem shift_aligned (a : Aligned t Γ Δ Ξ) {x y z : ℝ}
    (hz : z = (1-t)*x + t*y) :
    Aligned t (Γ.shift (fun _ => up x)) (Δ.shift (fun _ => up y)) (Ξ.shift (fun _ => up z)) := by
  refine ⟨a.1,a.2.1,?_⟩
  have eq : up z = (1-t) • up x + t • up y := by rw [hz,up_add,up_mul,up_mul]
  rw [eq]
  exact a.2.2.mono fun _ hi => hi.shift _ _

theorem shift_price (a : Aligned t Γ Δ Ξ) {x y z : ℝ}
    (hz : z = (1-t)*x + t*y)
    (hp : Ξ.price = (1-t) • Γ.price + t • Δ.price) :
    (Ξ.shift (fun _ => up z)).price = (1-t) • (Γ.shift (fun _ => up x)).price +
      t • (Δ.shift (fun _ => up y)).price := by
  have eq : up z = (1-t) • up x + t • up y := by rw [hz,up_add,up_mul,up_mul]
  simp only [Ctx.price_shift,a.1,a.2.1,hp,eq,Costs.drift_mix,
    Asymptotic.mk_add,Asymptotic.mk_const_mul,smul_add]
  rw [add_add_add_comm ((1-t) • Γ.price) (t • Δ.price)]

end
end Erdos366.SharedEval
