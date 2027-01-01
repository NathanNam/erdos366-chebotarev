import A64Ann
import A64Wrap

namespace Erdos366.Action
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone Erdos366.Columns
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R]
variable (φ : R →+* GermRing u.toFilter X)

variable {S : Type} [CommRing S]

theorem restrict_ann (f : S →+* R) (P : BProbe L I X) :
    ann (chooseRep (φ.comp f)) P = (ann (chooseRep φ) P).comap f := by
  ext a
  obtain ⟨z,hz⟩ := GermRing.surj _ (φ (f a))
  have he : φ.comp f a = GermRing.mk _ z := hz.symm
  rw [Ideal.mem_comap,mem_ann,mem_ann,star_of_eq _ _ he,star_of_eq _ _ hz.symm]

open scoped TensorProduct
open NumberField

theorem change_span (E : Type) [Field E] (a b : R) :
    ((Ideal.span ({a,b} : Set R)).map (Over.l : R →+* Over E R)).comap
      (wrap E R).toRingHom =
    (Ideal.span ({algebraMap R (R ⊗[ℤ] 𝓞 E) a,algebraMap R (R ⊗[ℤ] 𝓞 E) b} : Set _)) := by
  let J := Ideal.span ({algebraMap R (R ⊗[ℤ] 𝓞 E) a,algebraMap R (R ⊗[ℤ] 𝓞 E) b} : Set _)
  have h : (Ideal.span ({a,b} : Set R)).map (Over.l : R →+* Over E R) =
      J.map (wrap E R).toRingHom := by
    unfold J
    have he (x : R) : (wrap E R).toRingHom (algebraMap R (R ⊗[ℤ] 𝓞 E) x) = Over.l x :=
      wrap_left E R x
    simp only [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,he]
  rw [h]
  exact J.comap_map_of_bijective _ (wrap E R).bijective

end
end Erdos366.Action
