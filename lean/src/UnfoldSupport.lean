import UnfoldStep

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {D : Mesh} {x y : Prof K}

omit [IsGalois ℚ K] in
theorem kernel_integrable (p : Nat.Primes) (δ : ℝ) (hx : D.Step x) (hy : D.Step y)
    (r : ℕ) : IntegrableOn
    (fun w => kernel M p δ (samples T x) (samples T y) r w / w^2) (Set.Ioi (0:ℝ)) := by
  let a := D.z 0
  let b := D.z D.N / (p.val:ℝ)^r
  let I := Set.Ico a b
  let f (w : ℝ) := kernel M p δ (samples T x) (samples T y) r w / w^2
  let F (q : Prof K) (m : Window.Mask D.N) (t : ℕ) :=
    Window.sample D.z q (Function.invFun T.label t) m
  let m (w : ℝ) := (Window.locate D.N D.z w, Window.locate D.N D.z ((p.val:ℝ)^r*w))
  let A (s : Window.Mask D.N × Window.Mask D.N) :=
    atEnds M p δ r (F x s.1) (F y s.1) (F x s.2) (F y s.2)
  have hm : Measurable m := (Window.measurable_locate D.N D.z).prodMk
    ((Window.measurable_locate D.N D.z).comp (measurable_const.mul measurable_id))
  have he {q : Prof K} (hq : D.Step q) (w : ℝ) (hw : 0 < w) :
      F q (Window.locate D.N D.z w) = samples T q w :=
    funext fun _ => Window.sample_locate hq _ hw
  have hi : IntegrableOn f I := by
    refine (Window.finite_integrable hm A D.positive b 2).congr_fun ?_ measurableSet_Ico
    intro w hw
    have hw' := D.positive.trans_le hw.1
    have hp := zero_lt_one.trans (Read366.pgt p)
    have h' : 0 < (p.val:ℝ)^r*w := by positivity
    dsimp only [A,m,f]
    rw [he hx _ hw',he hy _ hw',he hx _ h',he hy _ h',kernel_ends]
  refine (hi.integrable_indicator measurableSet_Ico).integrableOn.congr_fun ?_ measurableSet_Ioi
  intro w hw
  by_cases hw' : w ∈ I
  · exact Set.indicator_of_mem hw' f
  · simp only [Set.indicator_of_notMem hw',kernel_off T p δ r hx hy hw hw',zero_div]

theorem mesh_covers (D : Mesh) (p : Nat.Primes) {r : ℕ} (hr : r ≤ D.M) :
    D.z D.N / (p.val:ℝ)^r ≤ (p.val:ℝ)^(D.M-r)*D.z 0 := by
  have hp := zero_lt_one.trans (Read366.pgt p)
  rw [div_le_iff₀ (by positivity),mul_comm _ (D.z 0),mul_assoc,← pow_add,Nat.sub_add_cancel hr]
  exact D.covers.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast p.property.two_le) _) D.positive.le)

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.kernel_integrable
#print axioms Reflection.mesh_covers
