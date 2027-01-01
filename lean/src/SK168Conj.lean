import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
import OAI.NumberTheory.Transcendence.Arith.Local.Action
import Mathlib.FieldTheory.Galois.Basic

namespace Global366.SlotEnergy
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400

/-- Every embedding of a number field into the completion already
takes values in the chosen algebraic closure of the local field. -/
theorem local_conj_lift (F : Type) [Field F] [NumberField F] (p : Nat.Primes)
    (σ : F →+* ℂ_[p]) :
    ∃ s : F →+* PadicAlgCl p, ∀ a, algebraMap (PadicAlgCl p) ℂ_[p] (s a) = σ a := by
  let i := algebraMap (PadicAlgCl p) ℂ_[p]
  let f : (F →+* PadicAlgCl p) → (F →+* ℂ_[p]) := fun s => i.comp s
  have hi : Function.Injective f := by
    intro s t he
    exact RingHom.ext (fun a => i.injective (DFunLike.congr_fun he a))
  have hc : Nat.card (F →+* PadicAlgCl p) = Nat.card (F →+* ℂ_[p]) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Embeddings.card, Embeddings.card]
  obtain ⟨s,hs⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩).surjective σ
  exact ⟨s,fun a => DFunLike.congr_fun hs a⟩

open OAI.NumberTheory.Transcendence.Arith.Local in
/-- Equal places give conjugacy in the local algebraic closure.
Its isometric action on the completion extends this equality. -/
theorem local_conjugate_ring (F : Type) [Field F] [NumberField F]
    (p : Nat.Primes) (σ τ : F →+* ℂ_[p]) (h : ∀ a, ‖σ a‖ = ‖τ a‖) :
    ∃ g : ℂ_[p] ≃+* ℂ_[p], (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ a, g (σ a) = τ a := by
  obtain ⟨s,hs⟩ := local_conj_lift F p σ
  obtain ⟨t,ht⟩ := local_conj_lift F p τ
  have he : PPlace.ofHom p s = PPlace.ofHom p t := by
    apply (PPlace.ofHom_eq_iff _ _).mpr
    intro a
    rw [PPlace.abv_ofHom, ← PadicComplex.norm_extends p (s a),
      ← PadicComplex.norm_extends p (t a), PadicComplex.coe_eq, PadicComplex.coe_eq, hs, ht, h]
  obtain ⟨g,hg⟩ := (PPlace.ofHom_eq_iff_exists_aut s t).mp he
  refine ⟨MulSemiringAction.toRingEquiv (GQp p) ℂ_[p] g, norm_smul_cp g, ?_⟩
  intro a
  change g • σ a = τ a
  rw [← hs, ← ht, ← algebraMap_gqp_apply, hg]

/-- Conjugacy for the rational algebra embeddings in local transport. -/
theorem local_conjugate (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
    (p : Nat.Primes) (σ τ : F →ₐ[ℚ] ℂ_[p]) (h : ∀ a, ‖σ a‖ = ‖τ a‖) :
    ∃ g : ℂ_[p] ≃+* ℂ_[p], (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ a, g (σ a) = τ a :=
  local_conjugate_ring F p σ.toRingHom τ.toRingHom h

end
end Global366.SlotEnergy

#print axioms Global366.SlotEnergy.local_conj_lift
#print axioms Global366.SlotEnergy.local_conjugate_ring
#print axioms Global366.SlotEnergy.local_conjugate
