import SK399End
import Mathlib.Algebra.MvPolynomial.Nilpotent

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


open Gauss PowerPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {F B μ : Type} [Field F] [Field B] (U : Finset μ)
set_option maxHeartbeats 5000000

def corner400 : ↥(unitSet302 U) ⊕ ↥(unitSet302 U) → Option μ ⊕ ↥(unitSet302 U) :=
  Sum.elim (fun t => .inl t.val) Sum.inr

def noiseOnly400 (p : MvPolynomial (Option μ ⊕ ↥(unitSet302 U)) F) : Prop :=
  ∃ q : MvPolynomial (↥(unitSet302 U) ⊕ ↥(unitSet302 U)) F, MvPolynomial.rename (corner400 U) q = p

theorem unit400 (v : AbsoluteValue B ℝ) (σ : F →+* B) (z : Option μ → B)
    (hσ : ∀ a, v (σ a) ≤ 1) (r : (MvPolynomial (Option μ ⊕ ↥(unitSet302 U)) F)ˣ) :
    v (ev331 U σ z (r:MvPolynomial (Option μ ⊕ ↥(unitSet302 U)) F)) = 1 := by
  obtain ⟨a,ha,he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp r.isUnit
  rw [he]
  exact scalar399 U v σ z hσ ha.unit

theorem noise400 (v : AbsoluteValue B ℝ) (hv : IsNonarchimedean v)
    (σ : F →+* B) (z : Option μ → B) (hσ : ∀ a, v (σ a) ≤ 1)
    (hz : ∀ i ∈ U, v (z (some i)) = 1) (p : MvPolynomial (Option μ ⊕ ↥(unitSet302 U)) F) (hp : noiseOnly400 U p) :
    v (ev331 U σ z p) ≤ 1 := by
  obtain ⟨q,rfl⟩ := hp
  have hz' (a : ↥(unitSet302 U)) : v (z a.val) = 1 := by
    obtain ⟨i,hi,he⟩ := mem302 a.property
    rw [← he,hz i hi]
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.rename_C,ev331,MvPolynomial.eval₂Hom_C]
    exact hσ c
  | add a b ha hb =>
    rw [map_add,map_add]
    exact add393 v hv ha hb
  | mul_X a i ha =>
    rw [map_mul,map_mul,MvPolynomial.rename_X]
    apply product393 v ha
    rw [ev331,MvPolynomial.eval₂Hom_X']
    cases i with
    | inl j => exact (hz' j).le
    | inr j =>
      change v ((z j.val)⁻¹) ≤ 1
      rw [map_inv₀,hz' j,inv_one]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.corner400
#print axioms Erdos366.Skeleton.Neutral.noiseOnly400
#print axioms Erdos366.Skeleton.Neutral.unit400
#print axioms Erdos366.Skeleton.Neutral.noise400
