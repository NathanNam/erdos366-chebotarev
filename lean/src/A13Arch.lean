import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global

/-! The archimedean cost is additive on nonzero products. Its sign for
integral tests follows by applying the checked product formula with no
finite places. -/
namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K X Y : Type} [Field K] [NumberField K]

theorem arch_tmul [Finite X] [Finite Y] {T : X → K} {U : Y → K}
    (hT : T ≠ 0) (hU : U ≠ 0) :
    Price.arch (tmul T U) = Price.arch T + Price.arch U :=
  Price.arch_tmul hT hU

theorem arch_one : Price.arch (fun _ : Unit => (1 : K)) = 0 :=
  Price.arch_unit (X := Unit) (K := K)

theorem arch_nonneg [Finite X] {T : X → K} (hT : T ≠ 0)
    (hi : ∀ x, IsIntegral ℤ (T x)) : 0 ≤ Price.arch T := by
  obtain ⟨_, h⟩ := ColdPrice.exists_pf K
  obtain ⟨_, hsum⟩ := h (RingHom.id K) (Layout.atom 0 X) hT hi ∅ (t := 1) zero_lt_one
  simpa using hsum

end
end Erdos366.Prices.Laws
