import CW11Choose

namespace Erdos366.RunFactors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts
variable {E : Type} [Field E] [NumberField E] {p : ℕ}

/-- In a completion every leaf uses all automorphisms. -/
def rational (E : Type) [Field E] [NumberField E] (p : ℕ) (hp : 0 < p) : Multiplier E :=
  ⟨(p : 𝓞 E), Nat.cast_ne_zero.mpr hp.ne'⟩

theorem same_norm {I J : Ideal (𝓞 E)} (inc : I ≤ J)
    (eq : Ideal.absNorm I = Ideal.absNorm J) (nz : Ideal.absNorm J ≠ 0) :
    I = J := by
  obtain ⟨K,hK⟩ := Ideal.dvd_iff_le.mpr inc
  rw [hK, map_mul] at eq
  have hn := mul_left_cancel₀ nz (eq.trans (mul_one _).symm)
  rw [hK,Ideal.absNorm_eq_one_iff.mp hn,← Ideal.one_eq_top,mul_one]

theorem completion_factor [IsGalois ℚ E] [Fact p.Prime]
    (sp : Split E p) (v : PPlace E p) :
    Generates v Finset.univ (rational E p (Fact.out : p.Prime).pos) := by
  have cp : (↑(Finset.univ : Finset Gal(E/ℚ)) : Set Gal(E/ℚ)).Pairwise
      (Function.onFun IsCoprime (primeAt v)) := by
    intro g _ k _ hk
    apply Ideal.isCoprime_iff_sup_eq.mpr
    exact (v.val.comap g.toRingHom).isMaximal.coprime_of_ne
      (v.val.comap k.toRingHom).isMaximal ((distinct sp v).ne hk)
  have norms (g : Gal(E/ℚ)) : Ideal.absNorm (primeAt v g) = p := by
    let w := v.comap g.toRingHom
    change Ideal.absNorm w.val.asIdeal = p
    rw [w.val.absNorm_eq, (sp w.val w.property).2, pow_one, w.property]
  unfold Generates
  apply same_norm
  · rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime cp, Ideal.span_singleton_le_iff_mem]
    simp only [Submodule.mem_iInf]
    intro g _
    let w := v.comap g.toRingHom
    change (p : 𝓞 E) ∈ w.val.asIdeal
    exact (FinPlace.prime_mem_iff _ _ (Fact.out : p.Prime)).mpr w.property
  · change Ideal.absNorm (Ideal.span ({(p : 𝓞 E)} : Set (𝓞 E))) = _
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, map_prod]
    simp only [norms, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun g _ => (norms g).trans_ne (Fact.out : p.Prime).ne_zero)

end
end Erdos366.RunFactors
