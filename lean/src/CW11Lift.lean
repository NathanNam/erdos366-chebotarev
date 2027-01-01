import CV11Apply

namespace Erdos366.DigitLifts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open NumberField Module Erdos366.DigitPrice
open scoped Classical

variable {E : Type} [Field E] [NumberField E] (m : Multiplier E)

/-- Least positive rational integer in the ideal. No step prime is chosen. -/
def modulus : ℕ := ringChar (Residue m)

theorem divides (p : ℕ) : modulus m ∣ p ↔ m.value ∣ (p : 𝓞 E) := by
  rw [modulus, ← ringChar.spec, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
    map_natCast]

theorem positive : 0 < modulus m := by
  have h : Fintype.card (Residue m) • (1 : Residue m) = 0 := card_nsmul_eq_zero
  rw [nsmul_eq_mul, mul_one, ringChar.spec] at h
  exact Nat.pos_of_dvd_of_pos h Fintype.card_pos

theorem at_most {p : ℕ} (hp : 0 < p) (hd : m.value ∣ (p : 𝓞 E)) :
    modulus m ≤ p := Nat.le_of_dvd hp ((divides m p).mpr hd)

/-- A nonnegative integral coordinate, strictly below the characteristic. -/
def trim (a : ℤ) := (a % (modulus m : ℤ)).toNat

theorem trim_int (a : ℤ) : (trim m a : ℤ) = a % (modulus m : ℤ) := by
  have h : 0 < (modulus m : ℤ) := by exact_mod_cast positive m
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ h.ne')

theorem trim_lt (a : ℤ) : trim m a < modulus m := by
  have h : 0 < (modulus m : ℤ) := by exact_mod_cast positive m
  have q := Int.emod_lt_of_pos a h
  rw [← trim_int] at q
  exact_mod_cast q

theorem trim_cast (a : ℤ) : (trim m a : Residue m) = (a : Residue m) := by
  rw [← Int.cast_natCast, trim_int]
  exact (CharP.intCast_eq_intCast_mod (Residue m) (ringChar (Residue m)) (a := a)).symm

/-- Reduce the coefficients of a lift in the fixed integral basis. -/
def box (x : 𝓞 E) : 𝓞 E :=
  ∑ i, (trim m ((RingOfIntegers.basis E).repr x i) : 𝓞 E) * RingOfIntegers.basis E i

theorem same_class (x : 𝓞 E) : reduce m (box m x) = reduce m x := by
  let b := RingOfIntegers.basis E
  have s : reduce m (∑ i, b.repr x i • b i) = reduce m x := by rw [b.sum_repr]
  rw [← s]
  simp only [box, b, map_sum, zsmul_eq_mul, map_mul, map_natCast, map_intCast, trim_cast]

/-- One section used throughout all alphabets and packets. -/
def boundedDigit (u : Residue m) : 𝓞 E :=
  if u = 0 then 0 else box m (Ideal.Quotient.mk_surjective u).choose

theorem digit_zero : boundedDigit m 0 = 0 := by simp [boundedDigit]

theorem digit_class (u : Residue m) : reduce m (boundedDigit m u) = u := by
  unfold boundedDigit
  split
  · rename_i h
    exact (map_zero _).trans h.symm
  · exact (same_class m _).trans (Ideal.Quotient.mk_surjective u).choose_spec

def basisSum (σ : E →+* ℂ) : ℝ :=
  ∑ i, ‖σ (RingOfIntegers.basis E i)‖

def fieldCost (K : Type) [Field K] [NumberField K] :=
  1 + ∑ σ : K →+* ℂ, basisSum σ

theorem basis_nonneg (σ : E →+* ℂ) : 0 ≤ basisSum σ :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem fieldCost_ge (K : Type) [Field K] [NumberField K] : 1 ≤ fieldCost K :=
  le_add_of_nonneg_right (Finset.sum_nonneg (fun σ _ => basis_nonneg σ))

theorem basis_le (σ : E →+* ℂ) : basisSum σ ≤ fieldCost E :=
  (Finset.single_le_sum (f := basisSum) (s := Finset.univ)
    (fun τ _ => basis_nonneg τ) (Finset.mem_univ σ)).trans (le_add_of_nonneg_left zero_le_one)

/-- The same bound holds for every preimage, even one of arbitrarily large height. -/
theorem box_le (x : 𝓞 E) (σ : E →+* ℂ) :
    ‖σ (box m x)‖ ≤ basisSum σ * (modulus m : ℝ) := by
  let b := RingOfIntegers.basis E
  let φ := σ.comp (algebraMap (𝓞 E) E)
  change ‖φ (∑ i, (trim m (b.repr x i) : 𝓞 E) * b i)‖ ≤
    (∑ i, ‖φ (b i)‖) * (modulus m : ℝ)
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (trim_lt m (b.repr x i)).le) (norm_nonneg _)

theorem digit_le (u : Residue m) (σ : E →+* ℂ) :
    ‖σ (boundedDigit m u)‖ ≤ fieldCost E * (modulus m : ℝ) := by
  unfold boundedDigit
  split
  · rw [RingOfIntegers.coe_eq_algebraMap,map_zero,map_zero,norm_zero]
    exact mul_nonneg (zero_le_one.trans (fieldCost_ge E)) (Nat.cast_nonneg _)
  · exact (box_le m _ σ).trans (mul_le_mul_of_nonneg_right (basis_le σ) (Nat.cast_nonneg _))

theorem digit_bound {p : ℕ} (hp : 0 < p) (hd : m.value ∣ (p : 𝓞 E))
    (u : Residue m) (σ : E →+* ℂ) :
    ‖σ (boundedDigit m u)‖ ≤ fieldCost E * p :=
  (digit_le m u σ).trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast at_most m hp hd) (zero_le_one.trans (fieldCost_ge E)))

/-- The specification in the preceding package, with the explicit section above. -/
theorem bounded_lifts :
    ∀ (E : Type) [Field E] [NumberField E],
      ∃ (C : ℝ) (lift : ∀ m : Multiplier E, Residue m → 𝓞 E),
        1 ≤ C ∧ ∀ m, lift m 0 = 0 ∧
        (∀ u, reduce m (lift m u) = u) ∧
        ∀ (p : ℕ), 0 < p → m.value ∣ (p : 𝓞 E) →
          ∀ u (σ : E →+* ℂ), ‖σ (lift m u)‖ ≤ C * p := by
  intro K _ _
  exact ⟨fieldCost K, boundedDigit, fieldCost_ge K, fun r =>
    ⟨digit_zero r, digit_class r, fun _ hp hd => digit_bound r hp hd⟩⟩

end
end Erdos366.DigitLifts
