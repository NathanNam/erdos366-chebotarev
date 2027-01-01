import AW78Table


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

variable {β V ι δ : Type} {A : β → Type} {k : V → Type} {t : Tree β δ}

abbrev Words (k : V → Type) (d : V → ℕ) := ∀ v, Fin (d v) → k v

/-- The digit map in the source factors through the transformed input. -/
def Codes (g : ∀ i, A i → Vec ι) (d : β → V → ℕ)
    (readout : ∀ i, Vec ι → Words k (d i)) :=
  ∀ i, Function.Bijective (readout i ∘ g i)

variable {g : ∀ i, A i → Vec ι} {d : β → V → ℕ}
    {readout : ∀ i, Vec ι → Words k (d i)}

theorem visible (all : ∀ i, occurs i t) (hc : Codes g d readout) :
    Determines (ports g) t :=
  whole_table all g fun i => Function.Injective.of_comp (hc i).1

variable [Fintype V] [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)]

def volume (k : V → Type) [∀ v, Fintype (k v)] (d : V → ℕ) : ℝ :=
  ∑ v, (d v : ℝ) * Real.log (Fintype.card (k v))

theorem volume_nonneg (d : V → ℕ) : 0 ≤ volume k d := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast
    (show 1 ≤ Fintype.card (k i) from Fintype.card_pos)))

theorem volume_card (d : V → ℕ) : Real.log (Fintype.card (Words k d)) = volume k d := by
  unfold Words volume
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,Real.log_pow]
  · intro i _
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

theorem log_port [∀ i, Nonempty (A i)] [∀ i, Fintype (A i)]
    (hc : Codes g d readout) (i : β) :
    Real.log (Set.range (ports g i)).ncard = volume k (d i) := by
  rw [port_card g i (Function.Injective.of_comp (hc i).1),
      Fintype.card_congr (Equiv.ofBijective _ (hc i)), volume_card]

end
end Erdos366.RawPacket
