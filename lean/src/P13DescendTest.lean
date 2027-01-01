import A13End

namespace Erdos366.Prices.Laws
open IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Adjoin the finite set of entries of a placed test. Nonvanishing and
integrality hold already in this coefficient field, with the original
index type and placement unchanged. -/
theorem descend_test {A : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
    (T : Test A) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (i : K →+* A)
      (a : T.index → K), i ∘ a = T.entries ∧ a ≠ 0 ∧ ∀ x, IsIntegral ℤ (a x) := by
  let K := adjoin ℚ (Set.range T.entries)
  have : FiniteDimensional ℚ K :=
    finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  let i := K.val.toRingHom
  let a : T.index → K := fun x => ⟨T.entries x, subset_adjoin _ _ ⟨x,rfl⟩⟩
  have h : i ∘ a = T.entries := rfl
  refine ⟨K, inferInstance, .mk, i, a, h, ?_, ?_⟩
  · intro ha
    apply T.nz
    rw [← h, ha]
    exact funext fun _ => map_zero i
  · intro x
    exact (isIntegral_algHom_iff i.toIntAlgHom i.injective).mp (T.integral x)

end Erdos366.Prices.Laws
