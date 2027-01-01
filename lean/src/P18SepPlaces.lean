import P18SepRep

/-! Integral at every place above p is sufficient for the actual
denominator convention used by the tensor-ring rows. -/
namespace Erdos366.Layer
open NumberField Global366 OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {E : Type} [Field E] [NumberField E] {m : ℕ} {ι : Type} {p : Nat.Primes}

theorem other_abv (v : FinPlace E) (hne : v.resPrime.val ≠ p.val) :
    v.abv p.val = 1 := by
  let w : PPlace E v.resPrime.val := ⟨v, rfl⟩
  change w.val.abv p.val = 1
  rw [← w.norm_embedding, map_natCast, ← map_natCast
    (algebraMap ℚ_[v.resPrime] (PadicAlgCl v.resPrime)), norm_algebraMap',
    Padic.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes v.resPrime.prop p.prop).mpr hne

theorem denominator_at_places (p : Nat.Primes) (x : E)
    (hx : ∀ v : FinPlace E, v.resPrime.val = p.val → v.abv x ≤ 1) :
    ∃ (n : ℕ) (z : 𝓞 E), n.Coprime p.val ∧ (n : E) * x = (z : E) := by
  obtain ⟨d, hd, hint⟩ :=
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x)).exists_integral_multiple
  have hnat : IsIntegral ℤ ((d.natAbs : E) * x) := by
    rw [zsmul_eq_mul] at hint
    rcases Int.natAbs_eq d with h | h
    · rwa [h, Int.cast_natCast] at hint
    · rw [h, Int.cast_neg, Int.cast_natCast, neg_mul] at hint
      simpa only [neg_neg] using hint.neg
  obtain ⟨e, n, hc, eq⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hd) p.val p.prop.ne_one
  have hi : IsIntegral ℤ ((n : E) * x) := by
    apply (FinPlace.isIntegral_iff _).mpr
    intro v
    by_cases hv : v.resPrime.val = p.val
    · have hle : v.abv (n : E) ≤ 1 := (FinPlace.isIntegral_iff _).mp (isIntegral_natCast n) v
      rw [map_mul]
      exact (mul_le_of_le_one_left (v.abv.nonneg _) hle).trans (hx v hv)
    · have hh := (FinPlace.isIntegral_iff _).mp hnat v
      rw [eq, Nat.cast_mul, Nat.cast_pow, mul_assoc, map_mul, map_pow, other_abv v hv,
        one_pow, one_mul] at hh
      exact hh
  exact ⟨n, ⟨_,hi⟩, (p.prop.coprime_iff_not_dvd.mpr hc).symm, rfl⟩

theorem represents_at_places (p : Nat.Primes) (x : E)
    (hx : ∀ v : FinPlace E, v.resPrime.val = p.val → v.abv x ≤ 1) :
    ∃ a : (prism p).R E, Represents p x a := by
  obtain ⟨_, _, hn, hz⟩ := denominator_at_places p x hx
  exact represents_of_denominator p hn hz

end
end Erdos366.Layer
