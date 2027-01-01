import ReflectLevel

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
open Filter
open scoped Topology
variable (T : Slots K M) (s : Aut K → ℝ → Prop)

theorem level_mean {D : Mesh} {x : Prof K} (hs : LabelProfile T x)
    (hx : D.Step x) (hy : D.Step (bit s)) :
    pol D x (bit s) = (∑ i, reflectedPair T D x (bit (level T s i))) / (fixes T).card := by
  have hp : 0 < ((fixes T).card : ℝ) := by exact_mod_cast fixes_pos T
  rw [eq_div_iff hp.ne',mul_comm,← level_mix T s hs hx hy]
  exact sum_congr rfl fun i _ => pol_reflected T hs hx (level_step T s hy i)

theorem level_limit {D : ℕ → Mesh} {x : ℕ → Prof K}
    (hs : ∀ n, LabelProfile T (x n)) (hx : ∀ n, (D n).Step (x n))
    (hy : ∀ n, (D n).Step (bit s))
    (h : ∀ i, Tendsto (fun n => reflectedPair T (D n) (x n) (bit (level T s i))) atTop (𝓝 0)) :
    Tendsto (fun n => pol (D n) (x n) (bit s)) atTop (𝓝 0) := by
  have he := (tendsto_finsetSum univ (fun i _ => h i)).div_const ((fixes T).card : ℝ)
  simp only [sum_const_zero,zero_div] at he
  exact he.congr' (Eventually.of_forall fun n => (level_mean T s (hs n) (hx n) (hy n)).symm)

theorem level_bound {D : Mesh} {x : Prof K} (hs : LabelProfile T x)
    (hx : D.Step x) (hy : D.Step (bit s)) {b : ℝ}
    (h : ∀ i, |reflectedPair T D x (bit (level T s i))| ≤ b) :
    |pol D x (bit s)| ≤ b := by
  have hp : 0 < ((fixes T).card : ℝ) := by exact_mod_cast fixes_pos T
  rw [level_mean T s hs hx hy,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s:=univ) (fun i _ => h i)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

end Reflection

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.level_mean
#print axioms Reflection.level_limit
#print axioms Reflection.level_bound
