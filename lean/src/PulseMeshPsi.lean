import PulseMeshAt
import Mathlib.NumberTheory.Chebyshev

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Reflection
variable {M : ℕ}

open Chebyshev
variable {D : Mesh}

theorem psi_grid (M : ℕ) (h : D.z 0 = 1) {x : ℝ} (hx : 0 < x) (hl : x < D.z D.N) :
    ψ x = ∑ p ∈ contributing M D, Real.log p.val *
      ∑ r ∈ range D.M, if (p.val:ℝ)^(r+1) ≤ x then (1:ℝ) else 0 := by
  have hN : ⌊Real.log x / Real.log 2⌋₊ ≤ D.M := by
    have hc := D.covers
    rw [h,one_mul] at hc
    apply Nat.floor_le_of_le
    rw [div_le_iff₀ (Real.log_pos (by norm_num)), ← Real.log_pow]
    exact Real.log_le_log hx (hl.le.trans hc)
  rw [psi_eq_sum_theta' hx.le hN]
  simp_rw [mul_sum]
  rw [sum_comm (s:=contributing M D)]
  have he : Icc 1 D.M = (range D.M).image (fun r => r+1) := by
    ext k
    cases k <;> simp
  rw [he,sum_image (by intro a _ b _ h; exact Nat.succ.inj h)]
  apply sum_congr rfl
  intro r _
  let S := (contributing M D).filter (fun p => (p.val:ℝ)^(r+1) ≤ x)
  have heq (p : ℕ) : p ≤ ⌊x ^ ((1 : ℝ) / ((r+1:ℕ):ℝ))⌋₊ ↔ (p:ℝ)^(r+1) ≤ x := by
    rw [Nat.le_floor_iff (Real.rpow_nonneg hx.le _),one_div,
      Real.le_rpow_inv_iff_of_pos (by positivity) hx.le (by positivity),Real.rpow_natCast]
  have hs : ∑ p ∈ contributing M D, Real.log p.val *
        (if (p.val:ℝ)^(r+1) ≤ x then (1:ℝ) else 0) = ∑ p ∈ S, Real.log p.val := by
    simp [S,Finset.sum_filter]
  rw [hs,theta]
  symm
  apply sum_bij (fun p _ => p.val)
  · intro p hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨p.prop.pos,(heq _).mpr (mem_filter.mp hp).2⟩,p.prop⟩
  · exact fun _ _ _ _ hp => Subtype.ext hp
  · intro q hq
    obtain ⟨hq, hq'⟩ := mem_filter.mp hq
    have hp := (heq q).mp (mem_Ioc.mp hq).2
    refine ⟨⟨q,hq'⟩,mem_filter.mpr ⟨?_,hp⟩,rfl⟩
    apply (contributing_iff M D ⟨q,hq'⟩).mpr
    rw [h,mul_one]
    exact Or.inr ((le_self_pow₀ (by exact_mod_cast hq'.one_le) (Nat.succ_ne_zero r)).trans_lt
      (hp.trans_lt hl))
  · exact fun _ _ => rfl

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
#print axioms psi_grid
