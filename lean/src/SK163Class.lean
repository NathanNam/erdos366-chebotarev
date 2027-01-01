import SK163Frob
import SK163Places
import SK161DensityWeight
import Degrees
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Finset Erdos366.Skeleton.Prime
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- The entire conjugacy class, with its actual finite cardinality. -/
def oldClass (σ : Gal(E/ℚ)) : Finset (Gal(E/ℚ)) :=
  univ.filter (IsConj σ)

omit [IsGalois ℚ E] in
theorem oldClass_mem (σ τ : Gal(E/ℚ)) : τ ∈ oldClass σ ↔ IsConj σ τ := by
  simp only [oldClass,mem_filter,mem_univ,true_and]

omit [IsGalois ℚ E] in
theorem oldClass_pos (σ : Gal(E/ℚ)) : 0 < ((oldClass σ).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨σ,(oldClass_mem σ σ).mpr (IsConj.refl σ)⟩)

/-- Prime counting convention. Include p exactly once when p is prime,
unramified in E and the Frobenius at some place over p belongs to this class. -/
def oldClassPrime (σ : Gal(E/ℚ)) (p : ℕ) : Prop :=
  Nat.Prime p ∧ (∀ v : FinPlace E, v.resPrime.val = p → v.e = 1) ∧
    ∃ v : PPlace E p, IsConj σ (frob v.val)

/-- Membership does not depend on the choice of place at an unramified prime. -/
theorem oldClassPrime_iff (σ : Gal(E/ℚ)) (p : Nat.Primes)
    (hu : ∀ v : FinPlace E, v.resPrime.val = p.val → v.e = 1)
    (w : PPlace E p.val) :
    oldClassPrime σ p.val ↔ frob w.val ∈ oldClass σ := by
  rw [oldClass_mem]
  refine ⟨fun ⟨_,_,v,h⟩ => ?_, fun h => ⟨p.property, hu, w, h⟩⟩
  obtain ⟨g,hg⟩ := old_place_transitive p v w
  exact h.trans (isConj_iff.mpr ⟨g,(old_frob_smul v.val g (hu v.val v.property)).symm.trans
    (congrArg frob hg)⟩)

/-- The local coefficient is constant on a conjugacy class. -/
theorem old_coefficient_conj (σ τ : Gal(E/ℚ)) (h : IsConj σ τ) (p : Nat.Primes)
    (hu : ∀ v : FinPlace E, v.resPrime.val = p.val → v.e = 1) :
    coefficient {σ} p.val = coefficient {τ} p.val := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  rw [old_coefficient_weight σ p hu,old_coefficient_weight _ p hu]
  refine Fintype.sum_equiv (old_place_perm p g) _ _ fun v => ?_
  rw [old_place_perm_weight,old_place_perm_val,old_frob_smul v.val g (hu v.val v.property)]
  simp only [mul_left_cancel_iff,mul_right_cancel_iff]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oldClass
#print axioms Erdos366.Skeleton.Neutral.oldClass_mem
#print axioms Erdos366.Skeleton.Neutral.oldClass_pos
#print axioms Erdos366.Skeleton.Neutral.oldClassPrime
#print axioms Erdos366.Skeleton.Neutral.oldClassPrime_iff
#print axioms Erdos366.Skeleton.Neutral.old_coefficient_conj
