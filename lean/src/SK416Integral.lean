import SK400End
import SK406End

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


open Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {F B μ : Type} [Field F] [Field B] (U : Finset μ)
set_option maxHeartbeats 6400000

def cleared416 (a : F) (p : MvPolynomial (Option μ ⊕ ↥(unitSet302 U)) F) : Prop :=
  ∃ q : MvPolynomial (↥(unitSet302 U) ⊕ ↥(unitSet302 U)) F, q ∈ intPoly _ F ∧
    p = MvPolynomial.C a * MvPolynomial.rename (corner400 U) q

theorem supported416 {a : F} {p : MvPolynomial (Option μ ⊕ ↥(unitSet302 U)) F}
    (h : cleared416 U a p) : noiseOnly400 U p := by
  obtain ⟨q,_,rfl⟩ := h
  exact ⟨MvPolynomial.C a * q,by rw [map_mul,MvPolynomial.rename_C]⟩

theorem control416 (v : AbsoluteValue B ℝ) (hv : IsNonarchimedean v)
    (σ : F →+* B) (z : Option μ → B) (hz : ∀ i ∈ U, v (z (some i)) = 1)
    {a : F} {p : MvPolynomial (Option μ ⊕ ↥(unitSet302 U)) F} (hp : cleared416 U a p) :
    v (ev331 U σ z p) ≤ v (σ a) := by
  obtain ⟨q,hi,rfl⟩ := hp
  rw [map_mul,map_mul]
  have hc : ev331 U σ z (MvPolynomial.C a) = σ a := by
    rw [ev331,MvPolynomial.eval₂Hom_C]
  rw [hc]
  apply mul_le_of_le_one_right (v.nonneg _)
  have hz' (i : ↥(unitSet302 U)) : v (z i.val) = 1 := by
    obtain ⟨j,hj,he⟩ := mem302 i.property
    rw [← he,hz j hj]
  obtain ⟨Q,rfl⟩ := hi
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C,MvPolynomial.rename_C,ev331,MvPolynomial.eval₂Hom_C]
    exact abv_le_one_of_isIntegral hv (map_isIntegral_int σ c.2)
  | add p q ha hb =>
    rw [map_add,map_add,map_add]
    exact add393 v hv ha hb
  | mul_X p i ha =>
    rw [map_mul,map_mul,map_mul,MvPolynomial.map_X,MvPolynomial.rename_X]
    apply product393 v ha
    rw [ev331,MvPolynomial.eval₂Hom_X']
    cases i with
    | inl j => exact (hz' j).le
    | inr j =>
      change v ((z j.val)⁻¹) ≤ 1
      rw [map_inv₀,hz' j,inv_one]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cleared416
#print axioms Erdos366.Skeleton.Neutral.supported416
#print axioms Erdos366.Skeleton.Neutral.control416
