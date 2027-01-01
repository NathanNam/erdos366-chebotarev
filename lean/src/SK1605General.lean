import SK1594Retain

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


open Global366.GainLink.Packet
omit [IsGalois ℚ E]
set_option maxHeartbeats 490000

theorem restrictGamma1605 {U J C : Type} [Fintype C] [Fintype J] [Fintype U]
    (B : Matrix J C (𝓞 E)) (A : Matrix U C (𝓞 E)) (f : U → J)
    (lt : J → J → Prop) (prior : U → U → Prop) (s : C → ℝ)
    (h : ∀ i, B (f i) = A i)
    (hf : ∀ i j, lt j (f i) ↔ ∃ k, prior k i ∧ j = f k) (i : U) :
    gamma B s lt (f i) = gamma A s prior i := by
  unfold gamma
  refine Finset.sum_congr rfl fun σ _ => ?_
  let a : U → EuclideanSpace ℂ C := fun j => WithLp.toLp 2 (fun c => σ (A j c : E) * (s c : ℂ))
  let b : J → EuclideanSpace ℂ C := fun j => WithLp.toLp 2 (fun c => σ (B j c : E) * (s c : ℂ))
  have row (j : U) : b (f j) = a j := by simp only [a,b,h]
  have eq : {z | ∃ j, lt j (f i) ∧ z = b j} = {z | ∃ j, prior j i ∧ z = a j} := by
    apply Set.ext
    intro z
    constructor
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨k,hk,rfl⟩ := (hf _ _).mp hj
      exact ⟨k,hk,row k⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨f j,(hf _ _).mpr ⟨j,hj,rfl⟩,(row j).symm⟩
  let F := fun (x : EuclideanSpace ℂ C) (S : Set (EuclideanSpace ℂ C)) =>
    Real.log (Metric.infDist x (Submodule.span ℂ S : Set (EuclideanSpace ℂ C)))
  exact congrArg₂ F (row i) eq

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.restrictGamma1605
