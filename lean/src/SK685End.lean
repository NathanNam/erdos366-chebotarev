import SK446End
import SK342End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Gauss Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators ComplexConjugate
variable {F ν X : Type} [Field F]
  (Y : Gauss.Trial F ν X) (U : Finset ν)
  (P : X → Y.gears.idx → MvPolynomial (Option ν ⊕ ↥(unitSet302 U)) F)

theorem conjEval685 {J : Type} (p : MvPolynomial J F) (τ : F →+* ℂ) (z : J → ℂ) :
    conj (MvPolynomial.eval₂Hom τ z p) =
      MvPolynomial.eval₂Hom (ComplexEmbedding.conjugate τ) (conj ∘ z) p :=
  MvPolynomial.eval₂_comp_left (starRingEnd ℂ) τ z p

theorem conj685 (τ : F →+* ℂ) (z : Option ν → ℂ) (x : X) (k : Y.gears.idx) :
    original300 Y U P (ComplexEmbedding.conjugate τ) (conj ∘ z) x k =
      conj (original300 Y U P τ z x k) := by
  have h : Sum.elim (conj ∘ z) (fun j : ↥(unitSet302 U) => ((conj ∘ z) j)⁻¹) =
      conj ∘ Sum.elim z (fun j : ↥(unitSet302 U) => (z j)⁻¹) := by
    funext j
    cases j <;> simp
  rw [original300,original300,map_add,map_mul,map_sub,map_one,conjEval685,conjEval685,h]
  rfl

variable {K Λ : Type} [Field K] [Fintype Λ] [Fintype X]

theorem place685 (ι : K →+* F) (φ : K →+* ℂ) (χ : Λ → ν → F)
    (r : Option ν → ℝ) (B : ℝ)
    (h : ∀ τ : F →+* ℂ, τ.comp ι = φ →
      ∀ z : Option ν → ℂ, (∀ o, ‖z o‖ = r o) →
      ∃ g : Λ → X → ℝ, (∀ j x, 0 ≤ g j x) ∧ (𝔼 j, 𝔼 x, g j x) ≤ B ∧
      ∀ j x, (∑ᶠ k, ‖original300 Y U P τ (fun o => τ (lift209 (χ j) o) * z o) x k‖^2)
        ≤ Real.exp (2*g j x))
    (τ : F →+* ℂ) (hp : InfinitePlace.mk φ = InfinitePlace.mk (τ.comp ι))
    (z : Option ν → ℂ) (hz : ∀ o, ‖z o‖ = r o) :
    ∃ g : Λ → X → ℝ, (∀ j x, 0 ≤ g j x) ∧ (𝔼 j, 𝔼 x, g j x) ≤ B ∧
      ∀ j x, (∑ᶠ k, ‖original300 Y U P τ (fun o => τ (lift209 (χ j) o) * z o) x k‖^2)
        ≤ Real.exp (2*g j x) := by
  rcases InfinitePlace.mk_eq_iff.mp hp.symm with ht | ht
  · exact h τ ht z hz
  have hu : (ComplexEmbedding.conjugate τ).comp ι = φ := ht
  obtain ⟨g,hg,hB,ha⟩ := h _ hu (conj ∘ z) (fun o => by simp [hz])
  refine ⟨g,hg,hB,?_⟩
  intro j x
  have he : (fun o => ComplexEmbedding.conjugate τ (lift209 (χ j) o) * (conj ∘ z) o) =
      conj ∘ (fun o => τ (lift209 (χ j) o) * z o) := by
    funext o
    simp only [ComplexEmbedding.conjugate_coe_eq,Function.comp_apply,map_mul]
  have hh := ha j x
  rw [he] at hh
  simpa only [conj685,Complex.norm_conj] using hh

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.conjEval685
#print axioms Erdos366.Skeleton.Neutral.conj685
#print axioms Erdos366.Skeleton.Neutral.place685
