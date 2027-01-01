import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
import Mathlib.FieldTheory.Galois.Basic

namespace Erdos366.Skeleton.Neutral
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] (p : Nat.Primes)

/-- All embeddings into the chosen algebraic closure at p are obtained
by precomposition with the Galois group. In particular its action on
the finite places over p is transitive, including at ramified primes. -/
theorem old_place_transitive (v w : PPlace E p.val) :
    ∃ g : Gal(E/ℚ), g • v.val = w.val := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let f : Gal(E/ℚ) → (E →+* PadicAlgCl p.val) := fun g =>
    v.embedding.comp (g : E →+* E)
  have hi : Function.Injective f := by
    intro g h e
    apply DFunLike.ext
    intro x
    exact v.embedding.injective (DFunLike.congr_fun e x)
  have hc : Nat.card (Gal(E/ℚ)) = Nat.card (E →+* PadicAlgCl p.val) := by
    rw [IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, Embeddings.card]
  obtain ⟨g, hg⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩).surjective w.embedding
  refine ⟨g⁻¹, Place.fin.inj (Place.ext fun x => ?_)⟩
  change (g⁻¹ • v.val).abv x = w.val.abv x
  rw [FinPlace.abv_smul]
  change v.val.abv (g x) = _
  rw [← v.norm_embedding (g x), ← w.norm_embedding x, ← hg]
  rfl

omit [IsGalois ℚ E] in
/-- Restrict the Galois action to one rational prime fibre. -/
def old_place_perm (g : Gal(E/ℚ)) : Equiv.Perm (PPlace E p.val) where
  toFun v := ⟨g • v.val, by rw [FinPlace.resPrime_smul, v.property]⟩
  invFun v := ⟨g⁻¹ • v.val, by rw [FinPlace.resPrime_smul, v.property]⟩
  left_inv v := Subtype.ext (inv_smul_smul g v.val)
  right_inv v := Subtype.ext (smul_inv_smul g v.val)

omit [IsGalois ℚ E] in
theorem old_place_perm_val (g : Gal(E/ℚ)) (v : PPlace E p.val) :
    (old_place_perm p g v).val = g • v.val := rfl

omit [IsGalois ℚ E] in
theorem old_place_perm_weight (g : Gal(E/ℚ)) (v : PPlace E p.val) :
    (old_place_perm p g v).place.weight = v.place.weight :=
  Place.weight_smul g v.place

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_place_transitive
#print axioms Erdos366.Skeleton.Neutral.old_place_perm
#print axioms Erdos366.Skeleton.Neutral.old_place_perm_val
#print axioms Erdos366.Skeleton.Neutral.old_place_perm_weight
