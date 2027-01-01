import ReflectFiber
import EnergyExample

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) (s : Aut K → ℝ → Prop)

def level (i : Fin (fixes T).card) : Aut K → ℝ → Prop :=
  fun g u => i.val < aggregate T (bit s) g u

omit [IsGalois ℚ K] in
theorem level_sided (i : Fin (fixes T).card) : LabelProfile T (bit (level T s i)) := by
  intro u g h hgh
  simp only [bit,level,aggregate_at,hgh]

theorem level_step {D : Mesh} (hy : D.Step (bit s)) (i : Fin (fixes T).card) :
    D.Step (bit (level T s i)) := by
  have ha : D.Step (aggregate T (bit s)) :=
    (pol_sum (fixes T) (fun k => pull k (bit s)) (fun k => pull_step k _ D hy) (stepNil D)).1
  refine ⟨D.positive,D.increasing,?_,?_⟩
  · intro g j hj u hu
    have he := ha.on_cell g j hj u hu
    unfold bit level
    rw [he]
  · intro g u hp hu
    unfold bit level
    rw [ha.off_grid g u hp hu]
    exact ite_eq_right (Nat.not_lt_zero _)

omit [IsGalois ℚ K] in
theorem levels_eq : (∑ i, bit (level T s i)) = aggregate T (bit s) := by
  funext g u
  have hb : aggregate T (bit s) g u ≤ (fixes T).card := by
    simp only [aggregate,Finset.sum_apply]
    apply le_trans (b:=∑ _k ∈ fixes T, 1)
    · refine sum_le_sum fun k _ => ?_
      unfold pull bit
      split <;> omega
    · simp
  simp only [Finset.sum_apply]
  refine Eq.trans ?_ (Diagonal.marked_count hb)
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i.val < aggregate T (bit s) g u <;> simp [bit,level,h]

theorem level_mix {D : Mesh} {x : Prof K} (hs : LabelProfile T x)
    (hx : D.Step x) (hy : D.Step (bit s)) :
    (∑ i, pol D x (bit (level T s i))) = (fixes T).card * pol D x (bit s) := by
  have he := (pol_sum univ (fun i => bit (level T s i)) (level_step T s hy) hx).2
  rw [levels_eq,pol_comm,(aggregate_pol T hs hx hy).2] at he
  exact (sum_congr rfl (fun _ _ => pol_comm _ _ _)).trans he.symm

end Reflection

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.level_sided
#print axioms Reflection.level_step
#print axioms Reflection.levels_eq
#print axioms Reflection.level_mix
