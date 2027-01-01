import A13Product

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A K I X Y : Type} [Field K] [NumberField K] [Field A]
variable {H : ColdPrice A} {i : K →+* A} {t : ℝ} {s : Finset (FinPlace K)}

/-- The excess functions of actual nonzero integral tensors form an
additive monoid, all on the same space of samples. -/
def scores (H : ColdPrice A) (i : K →+* A) (t : ℝ) (s : Finset (FinPlace K)) :
    AddSubmonoid (Bundle H i t s → ℝ) where
  carrier := Set.range (fun T : Test K => excess (H := H) (i := i) (t := t) (s := s) T)
  zero_mem' := ⟨trivialTest K,funext excess_trivial⟩
  add_mem' := by
    rintro _ _ ⟨T,rfl⟩ ⟨U,rfl⟩
    exact ⟨T.tensor U,excess_tensor T U⟩

theorem combined_test [Fintype I] (H : ColdPrice A) (i : K →+* A) (t : ℝ)
    (s : Finset (FinPlace K)) (T : I → Test K) (n : I → ℕ) :
    ∃ U : Test K, ∀ P : Bundle H i t s, excess U P =
      ∑ j, (n j : ℝ) * excess (T j) P := by
  let a (j : I) := excess (H := H) (i := i) (t := t) (s := s) (T j)
  have hm (j) : a j ∈ scores H i t s := ⟨T j,rfl⟩
  have h : (∑ j, n j • a j) ∈ scores H i t s :=
    (scores H i t s).sum_mem fun j _ => (scores H i t s).nsmul_mem (hm j) (n j)
  obtain ⟨U,hU⟩ := h
  refine ⟨U, fun P => ?_⟩
  exact (congrFun hU P).trans (by simp [a, Finset.sum_apply, nsmul_eq_mul])

theorem weighted_tests [Fintype I] (hf : H.ProductFormulaAt i) (ht : 0 < t)
    (s : Finset (FinPlace K)) (T : I → Test K) (n : I → ℕ) :
    ∃ P : Bundle H i t s, ∑ j, (n j : ℝ) * excess (T j) P ≤ 0 := by
  obtain ⟨U,hu⟩ := combined_test H i t s T n
  obtain ⟨P,hP⟩ := one_test hf ht s U
  exact ⟨P, (hu P).symm.le.trans hP⟩

end
end Erdos366.Prices.Laws
