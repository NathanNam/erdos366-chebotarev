import Q18ValTerms
import Q18Row

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}
variable [IsGalois ℚ E] [Fintype ι] [DecidableEq ι] (τ : ι → Layer.Slot p E)
    (q : ι → ℕ) (F : Coordinates p E m) (u : Fin m → Tilt p)
    {b c : ι → Fin m → E} (B : Clearing p b) (C : Clearing p c)
    (i : ι) (d : ι → E)

/-- Under an integral relation on the cleared rows, the off-diagonal
contribution vanishes after the other requests have been imposed. -/
theorem integral_adequate (z : ι → 𝓞 E)
    (hq : ∀ j, q j < q i → d j = 0) (ht : ∀ j, τ j ≠ τ i → d j = 0)
    (hi : c i = ∑ j, d j • b j)
    (hz : ∀ j, C.scale i * d j = (z j : E) * B.scale j) :
    Adequate τ (corrected B.lift F u) (corrected C.lift F u) q i ((prism p).const E (z i)) := by
  intro x hx
  rw [lifted_formula B C F u i d z hi hz x, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    add_sub_cancel_right]
  apply Finset.dvd_sum
  intro j hj
  by_cases h : d j = 0
  · have hjz : z j = 0 := by
      have eq := hz j
      rw [h,mul_zero] at eq
      have hz0 := (mul_eq_zero.mp eq.symm).resolve_right (B.ne j)
      exact RingOfIntegers.coe_injective (hz0.trans (map_zero (algebraMap (𝓞 E) E)).symm)
    rw [hjz,map_zero,zero_mul]
    exact dvd_zero _
  have same : τ j = τ i := Classical.byContradiction fun hne => h (ht j hne)
  have ord : q i ≤ q j := le_of_not_gt (fun hlt => h (hq j hlt))
  rw [show parameter τ i = parameter τ j from by unfold parameter; rw [same]]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ ord).trans (hx j (Finset.mem_erase.mp hj).1)) _

theorem integral_move (hu : ∀ j, u j ≠ 0)
    (hb : Independent τ b) (hc : Independent τ c)
    (hd : d i ≠ 0) (hq : ∀ j, q j < q i → d j = 0) (ht : ∀ j, τ j ≠ τ i → d j = 0)
    (he : ∀ j, j ≠ i → c j = b j) (hi : c i = ∑ j, d j • b j)
    (hs : ∀ j, j ≠ i → C.scale j = B.scale j)
    (z : ι → 𝓞 E) (hz : ∀ j, C.scale i * d j = (z j : E) * B.scale j) :
    colength τ (corrected C.lift F u) q = colength τ (corrected B.lift F u) q +
      charge τ q i (z i : E) := by
  have hne : (z i : E) ≠ 0 := by
    have h := mul_ne_zero (C.ne i) hd
    rw [hz i] at h
    exact left_ne_zero_of_mul h
  have hval : (direction τ i ((prism p).const E (z i)) : ℂ_[p]) = (τ i).2 (z i : E) := by
    change slotEv (prism p) (τ i).1 (τ i).2 _ = _
    rw [slotEv, Fontaine.pair_const]
    rfl
  have hv : direction τ i ((prism p).const E (z i)) ≠ 0 := by
    intro h
    rw [h, Subring.coe_zero] at hval
    exact ((map_ne_zero _).mpr hne) hval.symm
  have hh := one_change τ _ _ q i _
    (cleared_pivots τ F u hu hb B) (cleared_pivots τ F u hu hc C)
    (integral_adequate τ q F u B C i d z hq ht hi hz) hv
    (fun x j hj => lifted_other B C F u j (hs j hj) (he j hj) x)
  rw [hval] at hh
  exact hh

end
end Erdos366.Flag
