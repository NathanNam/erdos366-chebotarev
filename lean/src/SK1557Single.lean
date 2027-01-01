import SK186Read
import SK186Round
import SK159LogVolume
import SK1543End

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


open InnerProductSpace Finset
open scoped BigOperators NumberField
set_option maxHeartbeats 6200000
set_option maxRecDepth 16000
variable {N : ℕ} {A : Type} [Fintype A]

def localDepth1557 (M : Matrix (Fin N) A (𝓞 E)) (s : A → ℝ) (i : Fin N)
    (σ : E →+* ℂ) := Real.log ‖gramSchmidt ℂ (arr186 M s σ.toRatAlgHom) i‖

omit [IsGalois ℚ E] in
theorem totalLocal1557 (M : Matrix (Fin N) A (𝓞 E)) (s : A → ℝ) (i : Fin N) :
    ∑ σ : E →+* ℂ, localDepth1557 M s i σ = gamma M s (· < ·) i := by
  unfold gamma
  rw [← (RingHom.equivRatAlgHom E ℂ).sum_comp]
  apply Finset.sum_congr rfl
  intro σ _
  unfold localDepth1557
  rw [← logResidual]
  rfl

omit [IsGalois ℚ E] in
theorem single1557 (M : Matrix (Fin N) A (𝓞 E)) (s : A → ℝ) (i : Fin N) (σ : E →+* ℂ) :
    ∃ (c : Fin N → ℂ) (v : A → ℂ),
      c i = 1 ∧ (∀ j, c j ≠ 0 → j ≤ i) ∧
      (∀ x, ∑ j, c j * σ (M j x : E) = v x) ∧
      (∑ x, ‖v x‖^2 * (s x)^2) ≤ Real.exp (localDepth1557 M s i σ)^2 := by
  let r := arr186 M s σ.toRatAlgHom
  obtain ⟨c,hc,hr⟩ := residualCoefficients186 r i
  let v (x : A) := ∑ j, c j * σ (M j x : E)
  refine ⟨c,v,by simpa using hc i le_rfl,?_,fun _ => rfl,?_⟩
  · intro j h
    by_contra! e
    exact h ((hc j e.le).trans (ite_eq_right e.ne))
  have key (x : A) : gramSchmidt ℂ r i x = v x * (s x:ℂ) := by
    rw [← hr,coord186]
    unfold v
    rw [sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    exact (mul_assoc _ _ _).symm
  have eq : ‖gramSchmidt ℂ r i‖^2 = ∑ x, ‖v x‖^2 * (s x)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [key,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [← eq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  change _ ≤ Real.exp (Real.log ‖gramSchmidt ℂ r i‖)
  rcases (norm_nonneg (gramSchmidt ℂ r i)).eq_or_lt with hz|hp
  · exact hz.symm.le.trans (Real.exp_pos _).le
  · exact (Real.exp_log hp).symm.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.localDepth1557
#print axioms Erdos366.Skeleton.Neutral.totalLocal1557
#print axioms Erdos366.Skeleton.Neutral.single1557
