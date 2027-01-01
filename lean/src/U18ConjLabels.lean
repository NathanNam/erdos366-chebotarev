import U18Conj
import T18Support

namespace Erdos366.Embedding
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
variable (p : Nat.Primes) {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- Each branch in the list is represented by exactly one Galois label
relative to the chosen embedding, as in Spectral 5945–5948. -/
def branches (g : Fontaine.Branch p E) : Gal(E/ℚ) ≃ Fontaine.Branch p E :=
  let := g.toAlgebra
  ((RingHom.equivRatAlgHom E ℂ_[p]).trans (Normal.algHomEquivAut ℚ ℂ_[p] E)).symm

theorem branches_apply (g : Fontaine.Branch p E) (r : Gal(E/ℚ)) (x : E) :
    branches p g r x = g (r x) := rfl

/-- Replacing the chosen embedding while retaining the place gives one
isometric automorphism intertwining the full two branch tables. -/
theorem branches_conjugate (g h : Fontaine.Branch p E)
    (hv : PPlace.ofHom p.val g = PPlace.ofHom p.val h) :
    ∃ σ : ℂ_[p] ≃+* ℂ_[p], (∀ z, ‖σ z‖ = ‖z‖) ∧
      ∀ r : Gal(E/ℚ), σ.toRingHom.comp (branches p g r) = branches p h r := by
  have he (x) : ‖g x‖ = ‖h x‖ := by
    rw [← PPlace.abv_ofHom p.val g, hv,PPlace.abv_ofHom]
  obtain ⟨σ,hσ,hg⟩ := local_conjugacy p g h he
  exact ⟨σ,hσ,fun r => RingHom.ext (fun x => hg (r x))⟩

/-- The list of tagged rows before choosing an embedding at the place. -/
structure Tagged (E ι : Type) [Field E] [NumberField E] (m : ℕ) where
  label : ι → Gal(E/ℚ)
  b : ι → Fin m → E
  q : ι → ℕ
  active : ι → Set ℝ
  measurable : ∀ i, MeasurableSet (active i)
  support : ∃ l h : ℝ, 0 < l ∧ ∀ i, active i ⊆ Set.Icc l h
  free : ∀ (t : ℝ), 0 < t → ∀ v : Gal(E/ℚ),
    LinearIndependent E (fun i : {i // t ∈ active i ∧ label i = v} => b i.val)

variable {p} {ι : Type} {m : ℕ}
    (D : Tagged E ι m) (f : Fontaine.Branch p E)

/-- Composing all labels with one fixed embedding preserves independence
on each fibre of the original data. -/
def realize : Transport.Data p E ι m where
  g i := branches p f (D.label i)
  b := D.b
  q := D.q
  active := D.active
  measurable := D.measurable
  support := D.support
  free t ht v := by
    obtain ⟨r,rfl⟩ := (branches p f).surjective v
    let e : {i // t ∈ D.active i ∧ branches p f (D.label i) = branches p f r} →
        {i // t ∈ D.active i ∧ D.label i = r} :=
      fun i => ⟨i.val,i.property.1,(branches p f).injective i.property.2⟩
    refine (D.free t ht r).comp e ?_
    intro i j h
    have hv : (e i).val = (e j).val := congrArg Subtype.val h
    exact Subtype.ext hv

theorem realize_branch (i : ι) :
    (realize D f).g i = f.comp (D.label i).toRingEquiv.toRingHom := rfl

end
end Erdos366.Embedding
