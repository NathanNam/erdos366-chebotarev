import L62Natural

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
open Set Filter

open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets
variable {q : Nat.Primes}

theorem factor_span {z : Tilt q} (u : Vcyc q z) :
    ∃ a : (prism q).A, a • (1 : Vcyc q z) = u := by
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨a,rfl⟩ := reduction_surjective q v
  refine ⟨a,?_⟩
  change reduction q a • (1 : Vcyc q z) = _
  rw [Algebra.smul_def,mul_one]
  rfl

theorem factor_kill (z : Tilt q) (a : (prism q).A) (ha : z ∣ reduction q a) :
    a • (1 : Vcyc q z) = 0 := by
  change reduction q a • (1 : Vcyc q z) = _
  rw [Algebra.smul_def,mul_one]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ha)

theorem factor_p (z : Tilt q) : (q.val : (prism q).A) • (1 : Vcyc q z) = 0 := by
  apply factor_kill
  have he : reduction q (q.val : (prism q).A) = 0 := by
    rw [← RingHom.mem_ker,ker_reduction]
    exact Ideal.mem_span_singleton_self _
  rw [he]
  exact dvd_zero _

theorem factor_z (z : Tilt q) : bracket q z • (1 : Vcyc q z) = 0 := by
  apply factor_kill
  rw [reduction_bracket]

end
end Erdos366.Cyclic
