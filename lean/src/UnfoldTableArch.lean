import UnfoldTableDef

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace Reflection
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}
variable (T : Slots K M) {x y : Prof K} {X Y : Profile ℕ}

theorem table_R (hx : ∀ g u, x g u = X (T.label g) u) :
    R x = (Module.finrank ℚ K:ℝ) * tableR M X := by
  unfold R tableR
  rw [← mean_sum T]
  simp only [hx]

theorem table_B (hx : ∀ g u, x g u = X (T.label g) u) :
    B x = (Module.finrank ℚ K:ℝ) * tableB M X := by
  unfold B tableB
  rw [← mean_sum T]
  simp only [hx]

theorem table_arch (D : Mesh) (hx : ∀ g u, x g u = X (T.label g) u)
    (hy : ∀ g u, y g u = Y (T.label g) u) :
    archMix T D x y = (Module.finrank ℚ K:ℝ) * tableArch M D X Y := by
  have hg (g : Aut K) : gridValues D.z y g = tableGrid D Y (T.label g) := by
    funext m
    simp only [gridValues,tableGrid,hy]
  have hr (a : ℕ) (ha : a ∈ Ico 1 M) : readSide T D x a = tableGrid D X a :=
    funext fun m => table_read T hx (D.z m) a ha
  unfold archMix tableArch
  rw [← mean_sum T]
  apply sum_congr rfl
  intro g _
  have hl := T.lt g
  have hp := T.pos g
  have hn : M - T.label g ∈ Ico 1 M := mem_Ico.mpr (by omega)
  rw [against,hg,hr _ hn,hr _ (mem_Ico.mpr ⟨hp,hl⟩)]

end Reflection

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.table_R
#print axioms Reflection.table_B
#print axioms Reflection.table_arch
