import SK181PairStates

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ


open NumberField
variable {K : Type} [Field K] [NumberField K]

def base196 (v : FinPlace K) : FinPlace ℚ := primeIndex.symm v.resPrime

def point196 (v : FinPlace K) : PPlace K (base196 v).resPrime.val :=
  ⟨v,congrArg Subtype.val (primeIndex.apply_symm_apply v.resPrime).symm⟩

theorem fibre196 (u : FinPlace ℚ) (z : PPlace K u.resPrime.val) :
    base196 z.val = u := by
  apply primeIndex.injective
  rw [base196,Equiv.apply_symm_apply]
  exact Subtype.ext z.property

/-- All places in a finite test, preserving an arbitrary dependent
integrand on each fibre. The fibres contain no duplicate places. -/
theorem sum196 (V : Finset (FinPlace K))
    (f : ∀ u : FinPlace ℚ, PPlace K u.resPrime.val → ℝ) :
    ∑ v ∈ V, f (base196 v) (point196 v) =
      ∑ u ∈ V.image base196, ∑ z : PPlace K u.resPrime.val with z.val ∈ V, f u z := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun v _ => ⟨base196 v,point196 v⟩) ?_ ?_ ?_ ?_
  · intro v hv
    exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hv,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  · intro v _ w _ e
    exact congrArg (fun z : Σ u : FinPlace ℚ, PPlace K u.resPrime.val => z.2.val) e
  · rintro ⟨u,z⟩ hz
    refine ⟨z.val,(Finset.mem_filter.mp (Finset.mem_sigma.mp hz).2).2,?_⟩
    have hh := fibre196 u z
    apply Sigma.ext hh
    exact (Subtype.heq_iff_coe_eq (fun x : FinPlace K => iff_of_eq (congrArg (fun y : FinPlace ℚ => x.resPrime.val = y.resPrime.val) hh))).2 rfl
  · intro _ _
    rfl

/-- Transport the chosen embedding into the fixed closure of ℚ. -/
def embedding196 (K : Type) [Field K] [NumberField K] :
    AlgebraicClosure K →+* Qbar := by
  letI := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  exact (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure K) (M := Qbar)).toRingHom

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.base196
#print axioms Erdos366.Skeleton.Neutral.point196
#print axioms Erdos366.Skeleton.Neutral.fibre196
#print axioms Erdos366.Skeleton.Neutral.sum196
#print axioms Erdos366.Skeleton.Neutral.embedding196
