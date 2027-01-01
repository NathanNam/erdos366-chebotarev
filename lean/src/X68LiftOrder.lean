import T68LocalTap
import X68Alg

namespace Erdos366.Scale
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open NumberField
open Erdos366.Columns Erdos366.Jets Erdos366.Action Erdos366.Cyclic
open Erdos366.Rho Erdos366.Sep Erdos366.Frob Erdos366.Tile
variable {E : Type} [Field E] [NumberField E] {ℓ j L : ℕ}
variable {q : Nat.Primes} (G : Fontaine.Branch q E)
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
local notation "A" => IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers E (Tile.place G)
local notation "F" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E (Tile.place G)

/-- A nonzero local integer has a finite, nonnegative discrete order. -/
theorem order_exists (b : A) (hb : b ≠ 0) :
    ∃ ℓ : ℕ, Valued.v (algebraMap A F b) = exp (-(ℓ:ℤ)) := by
  have h := adicCompletionIntegers.integers E (Tile.place G)
  have h0 : algebraMap A F b ≠ 0 := fun he => hb (h.hom_inj (he.trans (map_zero _).symm))
  let t : ℤᵐ⁰ := Valued.v (algebraMap A F b)
  have ht : t ≠ 0 := by simpa [t] using h0
  have hr : log t ≤ 0 := by
    rw [log_le_iff_le_exp ht,exp_zero]
    exact h.map_le_one b
  refine ⟨(-log t).toNat,?_⟩
  rw [Int.toNat_of_nonneg (neg_nonneg.mpr hr),neg_neg,exp_log ht]

theorem local_prime_value :
    Valued.v (algebraMap A F (q.val : A)) = exp (-((Tile.place G).e : ℤ)) := by
  rw [← map_natCast (algebraMap (𝓞 E) A),map_local_eq,valuedAdicCompletion_eq_valuation',
    map_natCast]
  have h := (Tile.place G).valuation_resPrime
  rw [place_prime G] at h
  exact h

/-- The completed alphabet at eL is the quotient by the rational prime power. -/
theorem prime_ideal (u : A) (hu : Valued.v (algebraMap A F u) = exp (-1 : ℤ)) (L : ℕ) :
    Ideal.span ({u^((Tile.place G).e * L)} : Set A) =
      Ideal.span ({(q.val : A)^L} : Set A) := by
  ext x
  rw [local_pow _ u hu,Ideal.mem_span_singleton,
    (adicCompletionIntegers.integers E (Tile.place G)).dvd_iff_le,map_pow,map_pow,
    local_prime_value G,← exp_nsmul]
  simp only [Nat.cast_mul,nsmul_eq_mul,neg_mul,mul_comm (L : ℤ)]

end
end Erdos366.Scale
