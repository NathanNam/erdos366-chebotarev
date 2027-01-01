import UnfoldLabelDef

/-! Polarizing the quadratic mass over the exact mesh and then grouping by label. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {D : Mesh} {x y : Prof K}

def slotSquares {G : Type} [Fintype G] (q : Profile G) (w : ℝ) : ℝ :=
  ∑ g, (q g w:ℝ)^2 / w^2

theorem squares_on_mesh {G : Type} [Fintype G] {q : Profile G} (hq : D.Step q) :
    IntegrableOn (slotSquares q) (Set.Ico (D.z 0) (D.z D.N)) ∧
    R2 q = ∫ w in Set.Ico (D.z 0) (D.z D.N), slotSquares q w := by
  have sub : Set.Ico (D.z 0) (D.z D.N) ⊆ Set.Ioi (0:ℝ) :=
    fun _ hw => D.positive.trans_le hw.1
  have hi (g : G) (_ : g ∈ univ) := Mesh.finite hq g
  have hall : IntegrableOn (slotSquares q) (Set.Ioi (0:ℝ)) := integrable_finsetSum _ hi
  refine ⟨hall.mono_set sub,?_⟩
  calc
    R2 q = ∫ w in Set.Ioi (0:ℝ), slotSquares q w := (integral_finsetSum _ hi).symm
    _ = _ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi sub
      intro w hw
      simp [slotSquares,hq.off_grid _ w hw.1 hw.2]

theorem squares_at (hs : LabelProfile T x) (ht : LabelProfile T y) (w : ℝ) :
    slotSquares (x+y) w - slotSquares x w - slotSquares y w =
      2 * (Module.finrank ℚ K:ℝ) *
        (avg M (fun a => T.sample x a w * T.sample y a w) / w^2) := by
  rw [mul_assoc,← mul_div_assoc,← mean_sum T]
  simp only [slotSquares,Pi.add_apply,Nat.cast_add,T.sample_at hs,T.sample_at ht,
    ← sum_sub_distrib,sum_div,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem mass_integrable (hs : LabelProfile T x) (ht : LabelProfile T y)
    (hx : D.Step x) (hy : D.Step y) :
    IntegrableOn (fun w => avg M (fun a => T.sample x a w * T.sample y a w) / w^2)
      (Set.Ico (D.z 0) (D.z D.N)) := by
  have he : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (mul_ne_zero two_ne_zero he)) _).mp
  simp_rw [← squares_at T hs ht]
  exact (((squares_on_mesh (stepPlus hx hy)).1).sub
    (squares_on_mesh hx).1).sub (squares_on_mesh hy).1

theorem mass_eq (hs : LabelProfile T x) (ht : LabelProfile T y)
    (hx : D.Step x) (hy : D.Step y) :
    R2 (x+y) - R2 x - R2 y =
      2 * (Module.finrank ℚ K:ℝ) * ∫ w in Set.Ico (D.z 0) (D.z D.N),
        avg M (fun a => T.sample x a w * T.sample y a w) / w^2 := by
  obtain ⟨ha,ea⟩ := squares_on_mesh (stepPlus hx hy)
  obtain ⟨hb,eb⟩ := squares_on_mesh hx
  obtain ⟨hc,ec⟩ := squares_on_mesh hy
  rw [ea,eb,ec,← integral_sub' ha hb,← integral_sub (ha.sub hb) hc,← integral_const_mul]
  simp only [Pi.sub_apply,squares_at T hs ht]

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.squares_on_mesh
#print axioms Reflection.squares_at
#print axioms Reflection.mass_integrable
#print axioms Reflection.mass_eq
