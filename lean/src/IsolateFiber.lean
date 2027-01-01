import IsolateTally

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census
variable {I J B : Type} [Fintype I] [Fintype J]

/-- Equality for all test functions builds a single reindexing, shared
by the two profiles over all slots. -/
theorem match_fibers (f : I → B) (g : J → B)
    (h : ∀ F : B → ℕ, (∑ i, F (f i)) = ∑ a, F (g a)) :
    ∃ e : I ≃ J, ∀ i, g (e i) = f i := by
  have hc (b : B) :
      Fintype.card {i // f i = b} = Fintype.card {a // g a = b} := by
    have hh := h (fun x => if x = b then 1 else 0)
    simp only [← sum_filter,sum_const,smul_eq_mul,mul_one] at hh
    simpa only [Fintype.card_subtype] using hh
  let e := fun b => Fintype.equivOfCardEq (hc b)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

theorem by_indices (j n : ℕ) (f : Fin j → Bool → Fin (n+1) → ℕ) :
    (∑ t, ∑ b, ∑ i, f t b i) = ∑ i, ∑ t, ∑ b, f t b i := by
  rw [sum_comm (f:=fun i t => ∑ b, f t b i)]
  exact sum_congr rfl (fun _ _ => sum_comm)
end Census

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.match_fibers
#print axioms Census.by_indices
