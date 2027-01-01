import AX78Moving


namespace Erdos366.DigitMotion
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

variable {α β V : Type} {u : Ultrafilter α} {T : Series u}
    [Fintype β] [Fintype V] {A : β → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    {k : V → Type} [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)]
    {tag : β → Sector} {d : β → V → ℕ}

theorem base_product (T : Series u) {κ : Type} [Fintype κ] {C : κ → Type}
    [∀ j, Finite (C j)] [∀ j, Nonempty (C j)] (B : ∀ j, Env (C j)) :
    (Ctx.pi (C := fun j _ => C j) fun j =>
      Ctx.base T (X := fun _ => C j) (fun _ => B j)) =
      Ctx.base T (X := fun _ => ∀ j, C j) (fun _ => Env.pi B) := by
  apply Ctx.ext
  · rfl
  funext i
  simp only [Ctx.pi_b, Ctx.base_b, Body.comap_tap]
  exact (Internal.tap_pi (T.lab i) (Y := C) 0 id).symm

def wordEnv (tag : β → Sector) (k : V → Type) (d : β → V → ℕ) :
    Env (∀ n, Words k (d n)) :=
  Env.pi fun n => Env.pi fun v => Env.pi fun _ : Fin (d n v) => Env.atom (tag n) (k v)

theorem base_motion (T : Series u) (tag : β → Sector) (k : V → Type)
    [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)] (d : β → V → ℕ) :
    motion T tag k d 0 = Ctx.base T (X := fun _ => ∀ n, Words k (d n))
      (fun _ => wordEnv tag k d) := by
  unfold motion wordEnv
  simp only [at_zero, base_product]

end
end Erdos366.DigitMotion
