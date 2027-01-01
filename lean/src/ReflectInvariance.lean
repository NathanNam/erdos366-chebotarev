import ReflectMove

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (k : Aut K) (x y : Prof K) (D : Mesh)

omit [IsGalois ℚ K] in
theorem mass_pull : B (pull k x) = B x ∧ R (pull k x) = R x ∧ R2 (pull k x) = R2 x :=
  ⟨Equiv.sum_comp (Equiv.mulRight k)
      (fun g => ∫ u in Set.Ioi (0:ℝ), (x g u:ℝ)/u),
    Equiv.sum_comp (Equiv.mulRight k)
      (fun g => ∫ u in Set.Ioi (0:ℝ), (x g u:ℝ)/u^2),
    Equiv.sum_comp (Equiv.mulRight k)
      (fun g => ∫ u in Set.Ioi (0:ℝ), (x g u:ℝ)^2/u^2)⟩

theorem value_pull : D.value (pull k x) = D.value x := by
  obtain ⟨hb,hr,hr₂⟩ := mass_pull k x
  simp only [Mesh.value,hb,hr,hr₂,Mesh.A,archGrid,arch_pull,Mesh.C,fullContact,fullContactPrime,
    fullContactAt,fn_pull]

theorem pol_pull : pol D (pull k x) (pull k y) = pol D x y := by
  rw [pol,pol,show pull k x + pull k y = pull k (x+y) from rfl,
    value_pull,value_pull,value_pull]

end Reflection

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.mass_pull
#print axioms Reflection.value_pull
#print axioms Reflection.pol_pull
