import SK297Clear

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
open scoped BigOperators
variable {F B ν X : Type} [Field F] [Field B]
  (Y : Gauss.Trial F ν X) (j₀ : ∀ s, Y.idx s) (hj : ∀ s x, Y.coeff s (j₀ s) x = 1)
  (U : Finset ν) (m : ℕ)

theorem family297 {I : Type} [Fintype I] (P : I → MvPolynomial (ν ⊕ ↥U) F) :
    ∃ n : ℕ, ∀ m ≥ n, ∃ Q : I → MvPolynomial ν F,
      ∀ (i : I) (σ : F →+* B) (z : ν → B), (∀ j ∈ U, z j ≠ 0) →
        MvPolynomial.eval₂Hom σ z (Q i) = (∏ j ∈ U, z j)^m *
          MvPolynomial.eval₂Hom σ (Sum.elim z (fun j : ↥U => (z j)⁻¹)) (P i) := by
  choose a A hA using fun i => clear297 (B:=B) U (P i)
  refine ⟨univ.sup a,?_⟩
  intro m hm
  refine ⟨fun i => mask297 U (m-a i) * A i,?_⟩
  intro i σ z hz
  have hi : a i ≤ m := (le_sup (f:=a) (mem_univ i)).trans hm
  rw [map_mul,hA i σ z hz,mask297,map_pow,map_prod,← mul_assoc]
  simp only [MvPolynomial.eval₂Hom_X',← pow_add,Nat.sub_add_cancel hi]

/-- At a unit noise point the inverse coordinates are the conjugates.
Thus the cleared family has exactly the same absolute values. -/
theorem complex297 {I : Type} [Fintype I] (P : I → MvPolynomial (ν ⊕ ↥U) F) :
    ∃ n : ℕ, ∀ m ≥ n, ∃ Q : I → MvPolynomial ν F,
      ∀ (i : I) (σ : F →+* ℂ) (z : ν → ℂ), (∀ j ∈ U, ‖z j‖ = 1) →
        ‖MvPolynomial.eval₂Hom σ z (Q i)‖ =
          ‖MvPolynomial.eval₂Hom σ (Sum.elim z (fun j : ↥U => star (z j))) (P i)‖ := by
  obtain ⟨n,hn⟩ := family297 (B:=ℂ) U P
  refine ⟨n,fun m hm => ?_⟩
  obtain ⟨Q,hQ⟩ := hn m hm
  refine ⟨Q,fun i σ z hz => ?_⟩
  have h₀ (j) (hj : j ∈ U) : z j ≠ 0 := norm_ne_zero_iff.mp (by rw [hz j hj];norm_num)
  have hh : (fun j : ↥U => (z j)⁻¹) = fun j : ↥U => star (z j) := by
    funext j
    apply inv_eq_of_mul_eq_one_right
    rw [Complex.star_def,Complex.mul_conj',hz j j.property]
    norm_num
  rw [hQ i σ z h₀,hh,norm_mul,norm_pow,norm_prod,prod_eq_one hz,one_pow,one_mul]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.family297
#print axioms Erdos366.Skeleton.Neutral.complex297
