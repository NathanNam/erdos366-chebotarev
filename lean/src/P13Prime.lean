import P13Induced

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A K I X Y : Type} [Field K] [NumberField K] [Field A]
variable {H : ColdPrice A} {i : K →+* A} {t : ℝ} {s : Finset (FinPlace K)}
variable [CharZero A] {F : Type} [Field F] [NumberField F] {j : F →+* A}
variable {v : FinPlace ℚ}

/-- Reindexing by the finite places of the rationals counts every prime exactly once. -/
def primeIndex : FinPlace ℚ ≃ Nat.Primes :=
  Equiv.ofBijective FinPlace.resPrime ⟨FinPlace.rat_resPrime_injective,by
    intro p
    let : Fact p.val.Prime := ⟨p.property⟩
    let w := Classical.arbitrary (PPlace ℚ p.val)
    exact ⟨w.val,Subtype.ext w.property⟩⟩

theorem normalized (q : LocalPair A v t) :
    q.place v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  simpa only [Rat.cast_natCast] using
    (q.over (v.resPrime.val : ℚ)).trans v.abv_resPrime

theorem weight_formula {p : ℕ} [Fact p.Prime] (w : PPlace K p) :
    w.val.place.weight =
      (Module.finrank ℚ_[p] w.place.Completion : ℝ) / Module.finrank ℚ K := by
  rw [PPlace.finrank]
  rfl

end
end Erdos366.Prices.Laws
