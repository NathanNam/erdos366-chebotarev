import T18Real
import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding
import OAI.NumberTheory.Transcendence.Arith.Local.Action

namespace Erdos366.Embedding
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open OAI.NumberTheory.Beal.Jets
variable (p : Nat.Primes) {E : Type} [Field E] [NumberField E]

/-- An embedding of the number field into the completed algebraic closure
already takes values in the algebraic closure before completion. -/
theorem to_closure (g : Fontaine.Branch p E) :
    ∃ f : E →+* Qpbar p, ∀ x, (f x : ℂ_[p]) = g x := by
  let ι := algebraMap (Qpbar p) ℂ_[p]
  have hi : ∀ x, g x ∈ Set.range ι := by
    intro x
    have ha : IsIntegral (Qpbar p) (g x) :=
      ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map g.toRatAlgHom).tower_top
    have he : g x ∈ algebraicClosure (Qpbar p) ℂ_[p] :=
      mem_algebraicClosure_iff.mpr ha.isAlgebraic
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
      (algebraicClosure (Qpbar p) ℂ_[p]),IntermediateField.mem_bot] at he
    exact he
  choose f hf using hi
  have hinj := ι.injective
  let G : E →+* Qpbar p := {
    toFun := f
    map_one' := hinj (by rw [hf,map_one,map_one])
    map_zero' := hinj (by rw [hf,map_zero,map_zero])
    map_mul' := fun a b => hinj (by rw [hf,map_mul,map_mul,hf,hf])
    map_add' := fun a b => hinj (by rw [hf,map_add,map_add,hf,hf])
  }
  exact ⟨G,hf⟩

/-- Equality of the induced absolute values gives one local Galois
element taking the first embedding to the second on the entire field. -/
theorem local_action (g h : Fontaine.Branch p E) (he : ∀ x, ‖g x‖ = ‖h x‖) :
    ∃ r : GQp p, ∀ x, r • g x = h x := by
  obtain ⟨g',hg⟩ := to_closure p g
  obtain ⟨h',hh⟩ := to_closure p h
  have hv : PPlace.ofHom p.val g' = PPlace.ofHom p.val h' := by
    apply (PPlace.ofHom_eq_iff _ _).mpr
    intro x
    rw [PPlace.abv_ofHom, ← PadicComplex.norm_extends p.val (g' x),
      ← PadicComplex.norm_extends p.val (h' x),hg,hh,he]
  obtain ⟨r,hr⟩ := (PPlace.ofHom_eq_iff_exists_aut g' h').mp hv
  refine ⟨r,fun x => ?_⟩
  rw [← hg, ← hh, ← coe_gqp_apply, hr]

theorem local_conjugacy (g h : Fontaine.Branch p E) (he : ∀ x, ‖g x‖ = ‖h x‖) :
    ∃ σ : ℂ_[p] ≃+* ℂ_[p], (∀ z, ‖σ z‖ = ‖z‖) ∧ ∀ x, σ (g x) = h x := by
  obtain ⟨r,hr⟩ := local_action p g h he
  exact ⟨MulSemiringAction.toRingEquiv (GQp p) ℂ_[p] r,norm_smul_cp r,hr⟩

/-- The same automorphism transports all branch labels, without choosing
a different local automorphism at each label. -/
theorem simultaneous_conjugacy (g h : Fontaine.Branch p E) (he : ∀ x, ‖g x‖ = ‖h x‖) :
    ∃ σ : ℂ_[p] ≃+* ℂ_[p], (∀ z, ‖σ z‖ = ‖z‖) ∧
      ∀ (r : E →+* E) (x : E), σ (g (r x)) = h (r x) := by
  obtain ⟨σ,hσ,hg⟩ := local_conjugacy p g h he
  exact ⟨σ,hσ,fun r x => hg (r x)⟩

end
end Erdos366.Embedding
