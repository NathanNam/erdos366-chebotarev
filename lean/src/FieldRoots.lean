import TwelveEndpoint

/-! Aggregate values are unchanged by relabeling root lists. The transport
to another embedding works for any field admitting the ring homomorphism. -/
namespace Global366.SlotEnergy.Component.Joint
open Read366 Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem list_sum_eq {K : Type} [Field K] [Infinite K] {A : ℤ} {U V : Idx → K}
    (hU : ∀ z, Read366.evalInt z (coverPoly A) = ∏ i, (z-U i))
    (hV : ∀ z, Read366.evalInt z (coverPoly A) = ∏ i, (z-V i)) (g : K → ℝ) :
    ∑ i, g (U i) = ∑ i, g (V i) := by
  obtain ⟨π,hπ⟩ := root_permutation U V
    ((eval_factorization _ _ hU).symm.trans (eval_factorization _ _ hV))
  simp_rw [hπ]
  exact Equiv.sum_comp π (fun i => g (V i))

theorem list_map {K E : Type} [Field K] [Field E] [NumberField E]
    {A : ℤ} {U : Idx → E} (e : E →ₐ[ℚ] ℂ)
    (h : ∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-e (U i)))
    (f : E →+* K) (z : K) :
    Read366.evalInt z (coverPoly A) = ∏ i, (z-f (U i)) := by
  have hE : (coverPoly A).map (algebraMap ℤ E) = ∏ i, (X-C (U i)) :=
    map_factorization e (AlgHom.id ℚ E) _ _ h
  have hK := congrArg (Polynomial.map f) hE
  rw [Polynomial.map_map,RingHom.ext_int (f.comp (algebraMap ℤ E)) (algebraMap ℤ K),
    Polynomial.map_prod] at hK
  simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] at hK
  rw [Read366.evalInt,← eval_map_algebraMap,hK,eval_prod]
  simp only [eval_sub,eval_X,eval_C]

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms list_sum_eq
#print axioms list_map
