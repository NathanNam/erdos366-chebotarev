import CarryShift
import EnergyWindowCore

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
  {M N : ℕ}

/- If a kernel element has unit norm at the other point, so does
the corresponding contact generator. No unramifiedness is needed. -/
omit [IsGalois ℚ K] in
theorem unit_of_test (P : Prism p K) (s t : Slot p K)
    (x : P.R) (hs : P.ev s x = 0) (ht : 1 ≤ ‖P.ev t x‖) :
    ‖P.ev t (P.eta s)‖ = 1 := by
  apply le_antisymm (P.norm_ev_le_one _ _)
  obtain ⟨y,hy⟩ := (P.ker _ _).mp hs
  rw [hy,map_mul,norm_mul] at ht
  exact ht.trans (mul_le_of_le_one_right (norm_nonneg _) (P.norm_ev_le_one _ _))

/- Evaluate one integral constant at both ends of a forward shift.
The reverse ordered term has the same test after taking a power. -/
omit [IsGalois ℚ K] in
theorem prism_separate (P : Prism p K) (i d : ℕ) (a b : Fontaine.Branch p K)
    (x : 𝓞 K) (hd : 1 ≤ ‖b x - a x ^ (p.val ^ d)‖) :
    ‖P.ev (i+d,b) (P.eta (i,a))‖ = 1 ∧ ‖P.ev (i,a) (P.eta (i+d,b))‖ = 1 := by
  have ha : ‖a x‖ ≤ 1 := by
    simpa only [P.ev_of] using P.norm_ev_le_one (i,a) (P.of x)
  have hb : ‖b x‖ ≤ 1 := by
    simpa only [P.ev_of] using P.norm_ev_le_one (i+d,b) (P.of x)
  have hu (y : ℂ_[p]) (h : ‖y‖ ≤ 1) :
      P.ev (i+d,b) (P.teich i y) = y ^ (p.val ^ d) := by
    rw [P.teich_consistent (P.isTeich_teich i y) i d a b,P.ev_teich _ _ _ h]
  have hv (y : ℂ_[p]) (h : ‖y‖ ≤ 1) :
      P.ev (i,a) (P.teich (i+d) y) ^ (p.val ^ d) = y := by
    rw [← P.teich_consistent (P.isTeich_teich (i+d) y) i d a b,P.ev_teich _ _ _ h]
  constructor
  · apply unit_of_test P _ _ (P.of x - P.teich i (a x))
    · rw [map_sub,P.ev_of,P.ev_teich _ _ _ ha]; exact sub_self _
    · simpa only [map_sub,P.ev_of,hu _ ha] using hd
  · apply unit_of_test P _ _ ((P.of x) ^ (p.val ^ d) - (P.teich (i+d) (b x)) ^ (p.val ^ d))
    · rw [map_sub,map_pow,map_pow,P.ev_of,P.ev_teich _ _ _ hb]; exact sub_self _
    · rw [map_sub,map_pow,map_pow,P.ev_of,hv _ hb,norm_sub_rev]
      exact hd

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms unit_of_test
#print axioms prism_separate
