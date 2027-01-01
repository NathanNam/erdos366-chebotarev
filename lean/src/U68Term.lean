import L63Alg
import Mathlib.Order.Filter.Basic

namespace Erdos366.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open Global366.Jet.L63
variable {S : Type} [CommRing S] {Y d U t X : S} {a j : ℕ}

/-- Reduction modulo the two target generators leaves at most the term
of index a. We only use divisibility, not cancellation in the ring. -/
theorem isolated (ha : a ≤ j) (ht : t ∣ U ^ (j-a+1))
    (h : (Y*d + U)^j ∈ Ideal.span ({t,Y^(a+1)} : Set S)) :
    Y^a * (d^a * U^(j-a) * (j.choose a : S)) ∈
      Ideal.span ({t,Y^(a+1)} : Set S) := by
  let I := Ideal.span ({t,Y^(a+1)} : Set S)
  have hmem : a ∈ Finset.range (j+1) := Finset.mem_range.mpr (by omega)
  rw [add_pow, ← Finset.add_sum_erase _ _ hmem] at h
  have he : ∑ i ∈ (Finset.range (j+1)).erase a,
      (Y*d)^i * U^(j-i) * (j.choose i : S) ∈ I := by
    apply sum_mem
    intro i hi
    have hn := (Finset.mem_erase.mp hi).1
    rw [Ideal.mem_span_pair]
    rcases lt_or_gt_of_ne hn with hl|hg
    · have hd := ht.trans (pow_dvd_pow U (show j-a+1 ≤ j-i by omega))
      obtain ⟨b,hb⟩ := dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right hd ((Y*d)^i)) (j.choose i : S)
      exact ⟨b,0,by rw [zero_mul,add_zero,mul_comm,hb]⟩
    · have hd := (pow_dvd_pow Y (show a+1 ≤ i from hg)).trans
        (pow_dvd_pow_of_dvd (dvd_mul_right Y d) i)
      obtain ⟨b,hb⟩ := dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left hd (U^(j-i))) (j.choose i : S)
      exact ⟨0,b,by rw [zero_mul,zero_add,mul_comm,hb]⟩
  have hz := I.sub_mem h he
  rw [add_sub_cancel_right, mul_pow, mul_assoc, mul_assoc] at hz
  rw [mul_assoc (d^a)]
  exact hz

theorem reduce_layer (hr : ∀ b, t ∣ Y*b → t ∣ b)
    (h : Y^a * X ∈ Ideal.span ({t,Y^(a+1)} : Set S)) :
    X ∈ Ideal.span ({t,Y} : Set S) := by
  obtain ⟨b,c,hc⟩ := Ideal.mem_span_pair.mp h
  have hd : t ∣ Y^a * (X - c*Y) := by
    refine ⟨b,?_⟩
    rw [mul_sub,← hc,pow_succ]
    ring
  obtain ⟨w,hw⟩ := regular_power hr a _ hd
  exact Ideal.mem_span_pair.mpr ⟨w,c,by rw [mul_comm w,← hw,sub_add_cancel]⟩

theorem transfer_sufficient (ha : a ≤ j) (he : Y ∣ X - U) (ht : t ∣ U ^ (j-a)) :
    X^j ∈ Ideal.span ({t,Y^(a+1)} : Set S) := by
  obtain ⟨c,b,hb⟩ := multiplier he ht (show a+1+(j-a) ≤ j+1 by omega)
  exact Ideal.mem_span_pair.mpr ⟨b,c,by rw [mul_comm b,← hb,sub_add_cancel]⟩

end
end Erdos366.Jets
