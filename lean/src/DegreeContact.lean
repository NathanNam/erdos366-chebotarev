import DegreeContactRows

/-! Exact sums of determinant contacts on the two shortest triples.
The prime sums run over all rational primes. -/
namespace Global366
open Read366 Fontaine93 Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {E : Type} [Field E] [NumberField E] {Z u : E} {a : ℕ}

omit [NumberField E] in
theorem det_one_product (hz : Z^2+Z+1=0) (u : E) :
    let d := detValue (1-u) (Z-Z^2*u)
    d (0,1) * d (1,0) * d (1,-1) = -(u^3-1) := by
  simp [detValue]
  linear_combination (Z^2*(u^3-u^2)+Z*(-u^3-u^2+2*u)+u^3-1)*hz

omit [NumberField E] in
theorem det_three_product (hz : Z^2+Z+1=0) (u : E) :
    let d := detValue (1-u) (Z-Z^2*u)
    d (1,-2) * d (1,1) * d (2,-1) = (2*Z+1)^3*(u^3+1) := by
  simp [detValue]
  linear_combination (-2*Z^4*u^3+Z^3*(2*u^3+6*u^2)+Z^2*(-3*u^3-3*u^2-6*u)
    + Z*(-7*u^3+3*u^2-6)+u^3-6*u^2+6*u-3)*hz

theorem cover_contacts (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u)) :
    (∑ f ∈ shortList.filter (fun f => f.form = 1), ∑' p, detAt f (1-u) (Z-Z^2*u) p) =
      3*(projective (1-u) (Z-Z^2*u) - archMean (1-u) (Z-Z^2*u)) +
      (log a + 6*log 2)/8 ∧
    (∑ f ∈ shortList.filter (fun f => f.form = 3), ∑' p, detAt f (1-u) (Z-Z^2*u) p) =
      3*(projective (1-u) (Z-Z^2*u) - archMean (1-u) (Z-Z^2*u)) +
      (log a + 6*log 2)/8 + 3*log 3/2 := by
  constructor
  · have he : shortLines.filter (fun r => lineForm r = 1) = {(0,1),(1,0),(1,-1)} := by
      decide +kernel
    have hp : meanLog (u^3-1) = (log a+6*log 2)/8 := by
      simpa [sub_eq_add_neg] using shift_mean ha hu (t:=-1) (Or.inr rfl)
    rw [short_triple hn he (by decide +kernel) (by decide +kernel),det_one_product hz,
      meanLog_neg,hp]
  · have he : shortLines.filter (fun r => lineForm r = 3) = {(1,-2),(1,1),(2,-1)} := by
      decide +kernel
    have hp : meanLog (u^3+1) = (log a+6*log 2)/8 := by
      simpa using shift_mean ha hu (t:=1) (Or.inl rfl)
    have ne : (2*Z+1)^3*(u^3+1) ≠ 0 := by
      rw [← det_three_product hz]
      exact mul_ne_zero (mul_ne_zero (detValue_ne hn (by decide +kernel))
        (detValue_ne hn (by decide +kernel))) (detValue_ne hn (by decide +kernel))
    rw [short_triple hn he (by decide +kernel) (by decide +kernel),det_three_product hz,
      meanLog_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne),hp,discriminator_mean hz]
    ring

end
end Global366
#print axioms Global366.det_one_product
#print axioms Global366.det_three_product
#print axioms Global366.cover_contacts
