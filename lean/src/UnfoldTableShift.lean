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

theorem avg_from_labels {a b : ℕ → ℝ}
    (h : ∀ g, a (T.label g) = b (T.label g)) : avg M a = avg M b := by
  apply mul_left_cancel₀ (show (Module.finrank ℚ K:ℝ) ≠ 0 by exact_mod_cast Module.finrank_pos.ne')
  rw [← mean_sum T,← mean_sum T]
  exact sum_congr rfl fun g _ => h g

omit [IsGalois ℚ K] in
theorem read_label (hx : ∀ g u, x g u = X (T.label g) u) (w : ℝ) (g : Aut K) :
    samples T x w (T.label g) = tableSample X w (T.label g) :=
  table_read T hx w _ (mem_Ico.mpr ⟨T.pos g,T.lt g⟩)

theorem table_along (p : Nat.Primes) (r : ℕ) (u w : ℝ)
    (hx : ∀ g v, x g v = X (T.label g) v) (hy : ∀ g v, y g v = Y (T.label g) v) :
    along M p r (samples T x u) (samples T y w) =
      along M p r (tableSample X u) (tableSample Y w) := by
  unfold along
  by_cases h : p.val = M
  · rw [ite_eq_left h,ite_eq_left h,avg_from_labels T (read_label T hx u),
      avg_from_labels T (read_label T hy w)]
  rw [ite_eq_right h,ite_eq_right h]
  apply avg_from_labels T
  intro g
  rw [← shifted_side T (T.lift h r).choose_spec, read_label T hx, read_label T hy]

theorem table_kernel (p : Nat.Primes) (δ : ℝ) (r : ℕ) (w : ℝ)
    (hx : ∀ g v, x g v = X (T.label g) v) (hy : ∀ g v, y g v = Y (T.label g) v) :
    kernel M p δ (samples T x) (samples T y) r w =
      kernel M p δ (tableSample X) (tableSample Y) r w := by
  unfold kernel
  by_cases h : r = 0
  · have hc : avg M (fun a => samples T x w a * samples T y w a) =
        avg M (fun a => tableSample X w a * tableSample Y w a) :=
      avg_from_labels T fun g => by rw [read_label T hx,read_label T hy]
    simp only [ite_eq_left h,hc,avg_from_labels T (read_label T hx w),
      avg_from_labels T (read_label T hy w)]
  rw [ite_eq_right h,ite_eq_right h,table_along T p r _ _ hx hy,table_along T p r _ _ hy hx]

end Reflection

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.avg_from_labels
#print axioms Reflection.read_label
#print axioms Reflection.table_along
#print axioms Reflection.table_kernel
