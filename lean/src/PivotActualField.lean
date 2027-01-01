import PivotActualGroups

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 2700
variable {K : Type} [Field K] [NumberField K] {M Z : ℕ} {X : ℝ}

open Read366 Profile366

theorem complex_marks (A : ℤ) :
    ∃ R : Idx → ℂ, ∀ z, evalInt z (coverPoly A) = ∏ i, (z-R i) := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq ((A:ℂ)+1) (n:=2) (by decide)
  obtain ⟨T,hT⟩ := Fontaine93.splitQuartic x
  obtain ⟨S,hS⟩ := Fontaine93.splitQuartic (-x)
  obtain ⟨U,V,_,_,h⟩ := Read366.cubes (A:ℂ) x T S hx hT hS
  exact ⟨Read366.join U V,Read366.productJoin A U V h⟩

theorem prime197 : Nat.Prime 197 := by decide

/-- The small test has an actual field, all 24 marks with multiplicity,
compact plans and nonempty diagonal groups simultaneously. -/
theorem example_field (A : ℤ) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F)
      (T : Slots F 197) (e : F →ₐ[ℚ] ℂ) (ζ : F) (U : Idx → F),
      Polynomial.IsSplittingField ℚ F (enlarged A 197) ∧ ζ^2+ζ+1=0 ∧
      (∀ z : ℂ, evalInt z (coverPoly A) = ∏ i, (z-e (U i))) ∧
      (∀ i, U i ≠ 0 ∧ Nonempty (Census.Certified T (1-U i) (ζ-ζ^2*U i) 2 1)) ∧
      (∀ g, Populated T g 192 1) := by
  obtain ⟨R,hR⟩ := complex_marks A
  have hz := zeta_eq hexRoot_coords.1 hexRoot_coords.2
  obtain ⟨F,ff,nf,gf,e,ζ,U,hf,he,hu⟩ := common_field A 197 (by decide) R hR hexRoot hz
  obtain ⟨T⟩ := slots_of_enlarged prime197 (by decide) hf
  have hz' : ζ^2+ζ+1=0 := by
    apply e.injective
    change e (ζ^2+ζ+1) = e 0
    rw [map_add,map_add,map_pow,map_one,map_zero,he,hz]
  refine ⟨F,ff,nf,gf,T,e,ζ,U,hf,hz',?_,?_,fun g => population T g le_rfl (by decide) (by decide)⟩
  · intro z
    simp only [hu,hR]
  · intro i
    have hu' : U i ≠ 0 := by
      apply (map_ne_zero_iff e e.injective).mp
      rw [hu]
      apply Ortho.root_nonzero (a:=A)
      rw [hR]
      exact Finset.prod_eq_zero (mem_univ i) (sub_self _)
    obtain ⟨C,_⟩ := Census.certified T hz' hu' e.toRingHom (canonical (Aut F))
      (show Even 2 from ⟨1,rfl⟩) (by decide) (show 0 < 1 by decide)
    exact ⟨hu',⟨C⟩⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
#print axioms complex_marks
#print axioms prime197
#print axioms example_field
