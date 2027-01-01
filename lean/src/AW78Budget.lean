import AW78Words
import AW78Arc


namespace Erdos366.RawPacket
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

variable {β δ V ι : Type} {A : β → Type} {k : V → Type} {t : Tree β δ}
    {g : ∀ i, A i → Vec ι} {d : β → V → ℕ}
    {readout : ∀ i, Vec ι → Words k (d i)} {a : ℝ}

def total (d : β → V → ℕ) : Tree β δ → V → ℕ
  | .leaf _ n => d n
  | .node _ _ l r => total d l + total d r

/-- The dyadic assignment makes the lengths additive at every gate. -/
def halves (d : β → V → ℕ) : Tree β δ → (V → ℕ) → Prop
  | .leaf _ n, K => d n = K
  | .node _ _ l r, K => ∃ q : V → ℕ, q + q = K ∧ halves d l q ∧ halves d r q

theorem dyadic_total {K : V → ℕ} (h : halves d t K) : total d t = K := by
  induction t generalizing K with
  | leaf _ _ => exact h
  | node _ _ _ _ l r =>
    obtain ⟨q,hq,hl,hr⟩ := h
    rw [total,l hl,r hr,hq]

variable [Fintype V] [∀ v, Fintype (k v)]

theorem volume_add (k : V → Type) [∀ i, Fintype (k i)] (l r : V → ℕ) :
    volume k (l+r) = volume k l + volume k r := by
  simp only [volume,Pi.add_apply,Nat.cast_add,add_mul, Finset.sum_add_distrib]

variable [∀ i, Nonempty (A i)] [∀ i, Fintype (A i)] [∀ v, Nonempty (k v)]

theorem upper_budget {O : Sector} (ha : 0 < a) (hb : a < 1)
    (hi : Centered a O) (hj : Leaves (fun J _ => Window a J) t)
    (hc : Codes g d readout) :
    weightSum (ports g) t ≤ O.mass * volume k (total d t) := by
  induction t with
  | leaf J n =>
    rw [weightSum,log_port hc,total]
    exact mul_le_mul_of_nonneg_right (window_mass ha hb hi hj) (volume_nonneg _)
  | node J _ l r il ir =>
    rw [weightSum,total,volume_add,mul_add]
    exact add_le_add (il hj.1) (ir hj.2)

end
end Erdos366.RawPacket
