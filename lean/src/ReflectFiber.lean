import ReflectInvariance

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M)

def fixes := univ.filter (fun k : Aut K => k T.root = T.root)

def aggregate (y : Prof K) : Prof K :=
  ∑ k ∈ fixes T, pull k y

omit [IsGalois ℚ K] in
theorem fixes_pos : 0 < (fixes T).card :=
  card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

omit [IsGalois ℚ K] in
theorem same_label (g k : Aut K) : T.label (g*k) = T.label g ↔ k T.root = T.root := by
  have he : T.label (g*k) = T.label g ↔ T.root^T.label (g*k) = T.root^T.label g :=
    ⟨congrArg (T.root^·),T.orderM.pow_inj (T.lt _) (T.lt _)⟩
  rw [he,← T.act,← T.act]
  exact g.injective.eq_iff

omit [IsGalois ℚ K] in
theorem aggregate_at (y : Prof K) (g : Aut K) (u : ℝ) :
    aggregate T y g u = ∑ h ∈ univ.filter (fun h => T.label h = T.label g), y h u := by
  simp only [aggregate,fixes,Finset.sum_apply,sum_filter]
  rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun h => if T.label h = T.label g then y h u else 0)]
  refine sum_congr rfl fun k _ => ?_
  change _ = if T.label (g*k) = T.label g then y (g*k) u else 0
  simp only [same_label,pull]

omit [IsGalois ℚ K] in
theorem aggregate_sided (y : Prof K) : LabelProfile T (aggregate T y) := by
  intro u g h hgh
  simp only [aggregate_at,hgh]

omit [IsGalois ℚ K] in
theorem fixed_pull {x : Prof K} (hs : LabelProfile T x) (k : Aut K) (hk : k ∈ fixes T) :
    pull k x = x := by
  funext g u
  apply Nat.cast_injective (R:=ℝ)
  exact hs u (g*k) g ((same_label T g k).mpr (mem_filter.mp hk).2)

theorem aggregate_pol {x y : Prof K} {D : Mesh} (hs : LabelProfile T x)
    (hx : D.Step x) (hy : D.Step y) :
    D.Step (aggregate T y) ∧ pol D x (aggregate T y) = (fixes T).card * pol D x y := by
  have ha := pol_sum (fixes T) (fun k => pull k y) (fun k => pull_step k y D hy) hx
  refine ⟨ha.1,?_⟩
  rw [pol_comm,aggregate,ha.2,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun k hk => ?_
  rw [pol_comm]
  exact (congrArg (fun z => pol D z (pull k y)) (fixed_pull T hs k hk).symm).trans
    (pol_pull k x y D)

end Reflection

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.fixes_pos
#print axioms Reflection.aggregate_at
#print axioms Reflection.aggregate_sided
#print axioms Reflection.aggregate_pol
