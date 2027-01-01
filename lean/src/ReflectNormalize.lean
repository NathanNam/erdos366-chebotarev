import ReflectFiber

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M)

omit [IsGalois ℚ K] in
theorem fiber_card {a : ℕ} (ha : a ∈ Ico 1 M) :
    (univ.filter fun h => T.label h = a).card = (fixes T).card := by
  obtain ⟨g,rfl⟩ := T.onto a (mem_Ico.mp ha).1 (mem_Ico.mp ha).2
  have he := aggregate_at T (fun _ _ => 1) g 0
  simpa only [aggregate,Finset.sum_apply,pull,sum_const,smul_eq_mul,mul_one] using he.symm

omit [IsGalois ℚ K] in
theorem side_sum (f : ℕ → ℝ) :
    (∑ g, f (T.label g)) = (fixes T).card * ∑ a ∈ Ico 1 M, f a := by
  have hl (g : Aut K) : T.label g ∈ Ico 1 M := mem_Ico.mpr ⟨T.pos g,T.lt g⟩
  calc
    _ = ∑ a ∈ Ico 1 M, ∑ _g ∈ univ.filter (fun g => T.label g = a), f a := by
      simp only [sum_filter]
      rw [sum_comm]
      simp [hl]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun a ha => ?_
      rw [sum_const,fiber_card T ha,nsmul_eq_mul]

theorem degree_count : (Module.finrank ℚ K : ℝ) =
    ((fixes T).card:ℝ)*((M:ℝ)-1) := by
  have he := side_sum T (fun _ => 1)
  simpa only [sum_const,card_univ,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,
    Nat.card_Ico,nsmul_eq_mul,mul_one,Nat.cast_sub T.prime.one_lt.le,Nat.cast_one] using he

theorem arch_labels (D : Mesh) {x y : Prof K} (hx : LabelProfile T x) (hy : LabelProfile T y) :
    (D.A (x+y) - D.A x - D.A y) / (Module.finrank ℚ K : ℝ) =
      (∑ a ∈ Ico 1 M, against T D x a (readSide T D y a)) / ((M:ℝ)-1) := by
  have he (g : Aut K) : gridValues D.z y g = readSide T D y (T.label g) :=
    funext fun m => (T.sample_at hy g (D.z m)).symm
  rw [arch_mix T D y hx,archMix,degree_count T]
  simp only [he]
  rw [side_sum T (fun a => against T D x a (readSide T D y a))]
  exact mul_div_mul_left _ _ (by exact_mod_cast (fixes_pos T).ne')

end Reflection

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.fiber_card
#print axioms Reflection.side_sum
#print axioms Reflection.degree_count
#print axioms Reflection.arch_labels
