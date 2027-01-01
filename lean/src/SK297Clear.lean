import SK297Shield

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

/-- Negative powers occur only on the designated noise coordinates.
A single finite power of their product clears a whole polynomial.
The output is simultaneous in the field embedding and evaluation point. -/
theorem clear297 (P : MvPolynomial (ν ⊕ ↥U) F) :
    ∃ (n : ℕ) (Q : MvPolynomial ν F), ∀ (σ : F →+* B) (z : ν → B),
      (∀ i ∈ U, z i ≠ 0) →
      MvPolynomial.eval₂Hom σ z Q = (∏ i ∈ U, z i)^n *
        MvPolynomial.eval₂Hom σ (Sum.elim z (fun i : ↥U => (z i)⁻¹)) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0,MvPolynomial.C c,fun σ z _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨a,A,hA⟩ := hp
    obtain ⟨b,B',hB⟩ := hq
    refine ⟨a+b,mask297 U b * A + mask297 U a * B',?_⟩
    intro σ z hz
    rw [map_add,map_mul,map_mul,hA σ z hz,hB σ z hz,map_add,pow_add]
    simp only [mask297,map_pow,map_prod,MvPolynomial.eval₂Hom_X']
    ring
  | mul_X p i hp =>
    obtain ⟨a,A,hA⟩ := hp
    rcases i with i|i
    · refine ⟨a,A * MvPolynomial.X i,?_⟩
      intro σ z hz
      rw [map_mul,hA σ z hz,map_mul]
      simp [mul_assoc]
    · refine ⟨a+1,A * (∏ j ∈ U.erase i.val, MvPolynomial.X j),?_⟩
      intro σ z hz
      rw [map_mul,hA σ z hz,map_mul,map_prod,pow_succ]
      have hi := hz i.val i.property
      have he : (∏ j ∈ U.erase i.val, z j) = (∏ j ∈ U, z j) * (z i.val)⁻¹ := by
        rw [← div_eq_mul_inv,eq_div_iff hi]
        exact prod_erase_mul _ _ i.property
      simp only [MvPolynomial.eval₂Hom_X',Sum.elim_inr,he]
      ring

theorem normMask297 (σ : F →+* ℂ) (z : ν → ℂ) (hz : ∀ i ∈ U, ‖z i‖ = 1) :
    ‖MvPolynomial.eval₂Hom σ z (mask297 U m)‖ = 1 := by
  simp only [mask297,map_pow,map_prod,MvPolynomial.eval₂Hom_X',norm_pow,norm_prod]
  rw [prod_eq_one hz,one_pow]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.clear297
#print axioms Erdos366.Skeleton.Neutral.normMask297
