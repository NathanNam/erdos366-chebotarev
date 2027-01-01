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

/- Transport the other generator's value with a Teichmüller lift. -/
omit [IsGalois ℚ K] in
theorem transport_le (P : Prism p K) (s t : Slot p K) :
    ‖P.ev t (P.eta s)‖ ^ (p.val ^ s.1) ≤ ‖P.ev s (P.eta t)‖ ^ (p.val ^ t.1) := by
  let y := P.teich t.1 (P.ev t (P.eta s))
  have ht : P.ev t y = P.ev t (P.eta s) := by
    exact P.ev_teich t.1 t.2 _ (P.norm_ev_le_one t _)
  have h0 : P.ev t (y - P.eta s) = 0 := by rw [map_sub,ht,sub_self]
  obtain ⟨b,hb⟩ := (P.ker _ _).mp h0
  have hs : ‖P.ev s y‖ ≤ ‖P.ev s (P.eta t)‖ := by
    have he := congrArg (P.ev s) hb
    rw [map_sub,map_mul,P.ev_eta_self,sub_zero] at he
    rw [he,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (P.norm_ev_le_one _ _)
  have h (u : Slot p K) :
      P.ev u y = P.ev (0,s.2) y ^ (p.val ^ u.1) := by
    simpa only [zero_add] using P.teich_consistent
      (show P.isTeich y from P.isTeich_teich _ _) 0 u.1 s.2 u.2
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (norm_nonneg _) hs (p.val ^ t.1))
  rw [← ht,h s,h t,norm_pow,norm_pow,← pow_mul,← pow_mul,mul_comm]

omit [IsGalois ℚ K] in
theorem ord_reciprocal (P : Prism p K) (s t : Slot p K) :
    (p.val:ℝ)^t.1 * ord p (P.ev s (P.eta t)) =
      (p.val:ℝ)^s.1 * ord p (P.ev t (P.eta s)) := by
  have he := congrArg Real.log (le_antisymm (transport_le P t s) (transport_le P s t))
  rw [Real.log_pow,Real.log_pow,Nat.cast_pow,Nat.cast_pow] at he
  unfold ord
  rw [← mul_div_assoc,← mul_div_assoc,mul_neg,mul_neg,he]

theorem kernel_reciprocal (v : PPlace K p.val) (i j : Fin N) (g h : Aut K) :
    1 / (p.val:ℝ)^i.val * fullKernel v i j g h =
      1 / (p.val:ℝ)^j.val * fullKernel v j i h g := by
  have hp : (p.val:ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  unfold fullKernel fullRaw
  simp only [show (i=j ∧ atBranch v g = atBranch v h) ↔ (j=i ∧ atBranch v h = atBranch v g) from
    and_congr eq_comm eq_comm]
  split
  · simp
  · have he := ord_reciprocal (Change.actual (prism p) K) (i.val,atBranch v g) (j.val,atBranch v h)
    dsimp only at he
    field_simp
    convert he using 1
    ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms transport_le
#print axioms ord_reciprocal
#print axioms kernel_reciprocal
