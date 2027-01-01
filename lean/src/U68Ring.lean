import U68Test

namespace Erdos366.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open Global366.Jet.L63 OAI.NumberTheory.Beal.Jets
variable {p : Nat.Primes} {F : Fontaine p} {S : Type} [CommRing S] {ι : F.A →+* S}
variable (A B : Place (F := F) ι)

variable {a j : ℕ}

def jet (t : S) (j : ℕ) : Ideal S :=
  Ideal.span ({t,A.ξ^j} : Set S)

theorem ring_test {u v : F.A} (hu : u ∈ F.T) (hv : v ∈ F.T) :
    jet A (ι u) j ≤ jet B (ι v) (a+1) ↔
      ‖B.e (ι u)‖ ≤ ‖B.e (ι v)‖ ∧ A.ξ^j ∈ jet B (ι v) (a+1) := by
  rw [jet,Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
  refine and_congr_left fun _ => ⟨fun h => pair_bound B h,fun h => ?_⟩
  obtain ⟨b,hb⟩ := cut_dvd B hu hv h
  exact Ideal.mem_span_pair.mpr ⟨b,0,by rw [zero_mul,add_zero,mul_comm b,hb]⟩

theorem ring_supply {u v : F.A} (hu : u ∈ F.T) (hv : v ∈ F.T) (ha : a < j)
    (h : max ‖B.e (ι u)‖ (‖B.e A.ξ‖^(j-a)) ≤ ‖B.e (ι v)‖) :
    jet A (ι u) j ≤ jet B (ι v) (a+1) :=
  (ring_test A B hu hv).mpr ⟨(max_le_iff.mp h).1,power_supply A B hv ha (max_le_iff.mp h).2⟩

theorem ring_iff {u v : F.A} (hu : u ∈ F.T) (hv : v ∈ F.T) (hv0 : v ≠ 0)
    (ha : a < j) (hbin : ¬ p.val ∣ j.choose a) :
    jet A (ι u) j ≤ jet B (ι v) (a+1) ↔
      max ‖B.e (ι u)‖ (‖B.e A.ξ‖^(j-a)) ≤ ‖B.e (ι v)‖ := by
  refine ⟨fun h => ?_,ring_supply A B hu hv ha⟩
  obtain ⟨he,hx⟩ := (ring_test A B hu hv).mp h
  exact max_le he (power_sharp A B hv hv0 ha hbin hx)

/-- At equal energies a single contact comparison gives equality in both
directions, even when p divides the common order. -/
theorem equal_ring {v : F.A} (hv : v ∈ F.T) (hj : 0 < j)
    (h : ‖B.e A.ξ‖ ≤ ‖B.e (ι v)‖) : jet A (ι v) j = jet B (ι v) j := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨u,hu,_,_,he⟩ := cut_lift B A.ξ
  have hr : ‖A.e B.ξ‖ ≤ ‖A.e (ι v)‖ := by
    rw [← reverse_contact A B hu he]
    rw [← he] at h
    exact bound_of_dvd A (cut_dvd B hu hv h)
  apply le_antisymm
  · apply ring_supply A B hv hv (Nat.lt_succ_self a)
    simpa using h
  · apply ring_supply B A hv hv (Nat.lt_succ_self a)
    simpa using hr

end
end Erdos366.Jets
