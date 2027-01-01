import Q18Product

namespace Erdos366.GraphLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open scoped Classical
open Erdos366.Flag
variable {E V W ι : Type} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] (b : ι → V) (x : ι → W)

/-- A single linear map sends all old outer rows to their earlier coordinates. -/
theorem prescribe (h : LinearIndependent E b) :
    ∃ T : V →ₗ[E] W, ∀ i, T (b i) = x i := by
  obtain ⟨r,hr⟩ := (Finsupp.linearCombination E b).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  refine ⟨(Finsupp.linearCombination E x).comp r, fun i => ?_⟩
  have e := LinearMap.congr_fun hr (Finsupp.single i 1)
  simp only [LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul,LinearMap.id_apply] at e
  rw [LinearMap.comp_apply,e,Finsupp.linearCombination_single,one_smul]

theorem prescribed_unique (q : ι → ℕ) (c : ι → V) (h : Moves E q b c)
    (T R : V →ₗ[E] W) (ht : ∀ i, T (b i) = x i) (hr : ∀ i, R (b i) = x i) (i : ι) :
    T (c i) = R (c i) := by
  have hc : c i ∈ level E q 0 b := by
    rw [h.2.2]
    exact Submodule.subset_span ⟨⟨i,Nat.zero_le _⟩,rfl⟩
  change c i ∈ Submodule.span E (Set.range (fun j : Active q 0 => b j.val)) at hc
  generalize c i = z at hc ⊢
  induction hc using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j,rfl⟩ := hv
    rw [ht,hr]
  | zero => rw [map_zero,map_zero]
  | add a d _ _ ha hd => rw [map_add,map_add,ha,hd]
  | smul t a _ ha => rw [map_smul,map_smul,ha]

end
end Erdos366.GraphLift
