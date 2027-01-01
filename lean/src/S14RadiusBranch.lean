import S14ResiduePlace

namespace Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open NumberField

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]

variable (g h : Fontaine.Branch p E)

/-- Agreement of the two residual maps after d steps of Frobenius. -/
def Close (d : ℕ) : Prop := ∀ b : 𝓞 E, ‖(g b)^(p.val^d) - h b‖ < 1

theorem close_same {d : ℕ} :
    Close g g d ↔ (PPlace.ofHom p g).val.f ∣ d := by
  constructor
  · intro hc
    by_contra hd
    obtain ⟨b,hb⟩ := residue_point g hd
    exact (hc b).ne hb
  · exact fun hd b => (radius_bound g hd b).trans_lt (radius_lt_one g)

variable [IsGalois ℚ E]

/-- All embeddings are obtained by composition with one chosen embedding. -/
theorem branch_aut : ∃ σ : Gal(E/ℚ), g.comp σ.toRingEquiv.toRingHom = h := by
  let F : Gal(E/ℚ) → Fontaine.Branch p E := fun σ => g.comp σ.toRingEquiv.toRingHom
  have hF : Function.Bijective F := by
    apply (Fintype.bijective_iff_injective_and_card F).mpr
    refine ⟨fun σ τ heq => ?_, ?_⟩
    · exact DFunLike.ext _ _ fun x => g.injective (RingHom.congr_fun heq x)
    · rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
        Fontaine.branch_card, RingOfIntegers.rank]
  exact hF.surjective h

theorem branch_integer (b : 𝓞 E) : ∃ a : 𝓞 E, g a = h b := by
  obtain ⟨σ,rfl⟩ := branch_aut g h
  exact ⟨RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom b,rfl⟩

theorem close_bound {d : ℕ} (hc : Close g h d) (b : 𝓞 E) :
    ‖(g b)^(p.val^d) - h b‖ ≤ radius g := by
  obtain ⟨a,ha⟩ := branch_integer g h b
  let c := b^(p.val^d) - a
  have heq : g c = (g b)^(p.val^d) - h b := by
    unfold c
    rw [ RingOfIntegers.coe_eq_algebraMap, map_sub, map_pow,
      map_sub, map_pow, ← ha]
  rw [← heq, radius_iff, ← FinPlace.abv_lt_one_iff, PPlace.abv_ofHom, heq]
  exact hc b

end
end Erdos366.Sep
