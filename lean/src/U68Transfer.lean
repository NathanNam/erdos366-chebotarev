import U68Energy

namespace Erdos366.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open Global366 Global366.SymStep Global366.Jet
open Global366.Jet.L63 Global366.Jet.L62 OAI.NumberTheory.Beal.Jets NumberField
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {s t : ℤ} {g h : Fontaine.Branch p K}

variable {u v w : Tilt p} {j k : ℕ}

theorem inclusion (s : ℤ) (g : Fontaine.Branch p K) (t : ℤ) (h : Fontaine.Branch p K)
    (hu : u ≠ 0) (hv : v ≠ 0) (j : ℕ) (hk : 1 ≤ k) :
    slotJet s g u j ≤ slotJet t h v k ↔
      nu p v ≤ nu p u ∧ (slotXi (prism p) s g)^j ∈ slotJet t h v k := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [← compare_cut t h hu hv]
  exact ring_test (actual s g) (actual t h) (bracket_mem p u) (bracket_mem p v)

theorem sufficient (hne : (s,g) ≠ (t,h)) (hu : u ≠ 0) (hv : v ≠ 0)
    (hk : 1 ≤ k) (hkj : k ≤ j)
    (hc : nu p v ≤ min (nu p u) (((j-k+1:ℕ):ℝ) * contact s g t h)) :
    slotJet s g u j ≤ slotJet t h v k := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [le_min_iff,show j-(a+1)+1 = j-a by omega] at hc
  exact ring_supply (actual s g) (actual t h) (bracket_mem p u) (bracket_mem p v) hkj
    (max_le ((compare_cut t h hu hv).mpr hc.1) ((compare_power hne hv _).mpr hc.2))

theorem sharp (hne : (s,g) ≠ (t,h)) (hu : u ≠ 0) (hv : v ≠ 0)
    (hk : 1 ≤ k) (hkj : k ≤ j) (hbin : ¬ p.val ∣ j.choose (k-1)) :
    slotJet s g u j ≤ slotJet t h v k ↔
      nu p v ≤ min (nu p u) (((j-k+1:ℕ):ℝ) * contact s g t h) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hi := ring_iff (actual s g) (actual t h) (bracket_mem p u) (bracket_mem p v)
    (bracket_ne_zero p hv) (show a < j from hkj) hbin
  rw [le_min_iff,show j-(a+1)+1 = j-a by omega,← compare_cut t h hu hv,
    ← compare_power hne hv,← max_le_iff]
  exact hi

theorem order_one (hne : (s,g) ≠ (t,h)) (hu : u ≠ 0) (hv : v ≠ 0)
    (hj : 1 ≤ j) : slotJet s g u j ≤ slotJet t h v 1 ↔
      nu p v ≤ min (nu p u) ((j:ℝ) * contact s g t h) := by
  have hn : ¬ p.val ∣ j.choose (1-1) := by simpa using p.prop.ne_one
  simpa only [Nat.sub_add_cancel hj] using sharp hne hu hv le_rfl hj hn

theorem equal_order (hne : (s,g) ≠ (t,h)) (hv : v ≠ 0) (hj : 1 ≤ j)
    (hc : nu p v ≤ contact s g t h) :
    slotJet s g v j = slotJet t h v j := by
  have hh := (compare_power hne hv 1).mpr (by simpa using hc)
  rw [pow_one] at hh
  exact equal_ring (actual s g) (actual t h) (bracket_mem p v) hj hh

end
end Erdos366.Jets
