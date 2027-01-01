import Q18Defs

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}

/-- Clear each finite list of field coefficients by a single nonzero integer
of the number field. -/
theorem common_multiple [Fintype ι] (a : ι → E) :
    ∃ (w : 𝓞 E) (z : ι → 𝓞 E), (w : E) ≠ 0 ∧ ∀ i, (z i : E) = (w : E) * a i := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 E)) a
  have num (i) : ∃ z : 𝓞 E, (z : E) = (d.val : E) * a i := by
    obtain ⟨v,hv⟩ := hd i
    rw [Algebra.smul_def] at hv
    exact ⟨v,hv⟩
  choose z hz using num
  refine ⟨d.val,z,?_,hz⟩
  intro he
  exact nonZeroDivisors.ne_zero d.property
    (RingOfIntegers.coe_injective (he.trans (map_zero (algebraMap (𝓞 E) E)).symm))

/-- One arbitrary multiplier per row, integral only after taking the product
with the row. The representatives may use different denominators prime to p. -/
structure Clearing (p : Nat.Primes) (b : ι → Fin m → E) where
  scale : ι → E
  ne : ∀ i, scale i ≠ 0
  lift : ι → Fin m → (prism p).R E
  rep : ∀ i k, Represents p (scale i * b i k) (lift i k)

def standard (p : Nat.Primes) (b : ι → Fin m → E) : Clearing p b := by
  choose w z hw hz using fun i => common_multiple (b i)
  refine ⟨fun i => (w i : E),hw,fun i k => (prism p).const E (z i k),?_⟩
  intro i k
  exact ⟨1,z i k,by simp,by simpa using (hz i k).symm,by simp⟩

def charge (τ : ι → Layer.Slot p E) (q : ι → ℕ) (i : ι) (x : E) : ℝ :=
  (q i : ℝ) * ((p.val:ℝ)^(-(τ i).1) * (-Real.log ‖(τ i).2 x‖))

omit [NumberField E] in
theorem charge_mul (τ : ι → Layer.Slot p E) (q : ι → ℕ) (i : ι) {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    charge τ q i (x * y) = charge τ q i x + charge τ q i y := by
  unfold charge
  rw [map_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr hx))
    (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr hy)),neg_add,mul_add,mul_add]

variable [IsGalois ℚ E] [Fintype ι] (τ : ι → Layer.Slot p E) (q : ι → ℕ)
    (F : Coordinates p E m) (u : Fin m → Tilt p) {b : ι → Fin m → E}

def adjusted (C : Clearing p b) : ℝ :=
  colength τ (corrected C.lift F u) q - ∑ i, charge τ q i (C.scale i)

def volume (b : ι → Fin m → E) : ℝ :=
  adjusted τ q F u (standard p b)

theorem cleared_pivots [DecidableEq ι] (hu : ∀ j, u j ≠ 0)
    (hb : Independent τ b) (C : Clearing p b) : Pivots τ (corrected C.lift F u) := by
  let a := fun i => C.scale i • b i
  have ha : Independent τ a := by
    intro i
    exact (hb i).units_smul (fun j => Units.mk0 _ (C.ne j.val))
  have h := local_frames τ a ha C.lift C.rep F u hu
  exact pivot_formula _ _ (fun k => (h k).1) (fun k i => ((h k).2 i).1)

end
end Erdos366.Flag
