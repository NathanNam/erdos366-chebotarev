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

theorem price_single (T : Series u) (J : Sector) (K : Type)
    [Fintype K] [Nonempty K] (h : ℝ) :
    (single T J K h).price = Asymptotic.const u
      (J.mass * h * Real.log (Fintype.card K)) := by
  unfold Ctx.price
  rw [← Asymptotic.mk_const]
  apply Asymptotic.mk_congr
  filter_upwards with i
  change (Body.tap (T.lab i) (up h) id).cost (Env.atom J K) = _
  rw [← Body.taps_singleton, Costs.cost_atom _ _ _ (Finset.singleton_nonempty _),
    Sector.w_singleton, Sector.dot_up, Nat.card_eq_fintype_card]

def slope (tag : β → Sector) (k : V → Type) [∀ v, Fintype (k v)] (d : β → V → ℕ) :=
  ∑ n, ∑ v, ∑ j : Fin (d n v),
    (tag n).mass * level j 1 * Real.log (Fintype.card (k v))

theorem price_motion (T : Series u) (tag : β → Sector) (k : V → Type)
    [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)] (d : β → V → ℕ) (z : ℝ) :
    (motion T tag k d z).price = Asymptotic.const u (z * slope tag k d) := by
  simp only [motion, Ctx.price_pi, price_single, slope, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun j _ => ?_
  congr 1
  unfold level
  ring

end
end Erdos366.DigitMotion
