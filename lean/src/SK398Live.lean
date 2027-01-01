import SK396Guard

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


open Erdos366.Prices.Cut
open Gauss PowerPrice
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {K X J I F B : Type} [Field K] [Field B] [Field F] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J I N)
local notation "ν[" b "]" => Var (P.Assign b) P.Term
set_option maxHeartbeats 5500000

variable [Fintype I]


theorem sum398 {L₁ : Type} (v : AbsoluteValue B ℝ) (hv : IsNonarchimedean v)
    (u : Finset L₁) (f : L₁ → B) (hf : ∀ i, v (f i) ≤ 1) :
    v (∑ i ∈ u, f i) ≤ 1 := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.sum_insert ha]
    exact add393 v hv (hf _) ih

theorem live398 (b : ℝ) (R : Rig F (P.Assign b) P.Term)
    (v : AbsoluteValue B ℝ) (hv : IsNonarchimedean v)
    (σ : F →+* B) (z : Option ν[b] → B) (hσ : ∀ a, v (σ a) ≤ 1)
    (hz : ∀ o ∈ noise298 P b, v (z (some o)) = 1)
    (x : P.Assign b) (i : I) (j : Fin (N+1)) :
    v (ev331 (noise298 P b) σ z
      (local333 P b R (ins331 (noise298 P b)) x i j)) ≤ 1 := by
  simp only [local333,map_add,map_sum,map_mul,insert331,MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C,Function.comp_apply]
  apply add393 v hv (hσ _)
  apply sum398 v hv
  intro l
  apply product393 v _ (hσ _)
  exact (hz _ (Finset.mem_image.mpr ⟨⟨i,j,l⟩,Finset.mem_univ _,rfl⟩)).le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sum398
#print axioms Erdos366.Skeleton.Neutral.live398
