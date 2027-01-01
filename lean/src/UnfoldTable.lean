import UnfoldTableShift
import UnfoldTableArch

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace Reflection
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

theorem table_net (T : Slots K M) (D : Mesh) {x y : Prof K} {X Y : Profile ℕ}
    (hx : ∀ g u, x g u = X (T.label g) u) (hy : ∀ g u, y g u = Y (T.label g) u) :
    netContact T D x y = (Module.finrank ℚ K:ℝ) * tableContact M D X Y := by
  have h (p : Nat.Primes) (r : ℕ) : slice T D x y p 0 r = tableSlice M D X Y p r := by
    unfold slice tableSlice
    simp_rw [fun w => table_kernel T p 0 r w hx hy]
  unfold netContact tableContact
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [seriesPart,h]
  ring

theorem table_normal (T : Slots K M) (D : Mesh) (x y : Prof K) (X Y : Profile ℕ)
    (hx : ∀ g u, x g u = X (T.label g) u) (hy : ∀ g u, y g u = Y (T.label g) u) :
    finitePair T D x y = (Module.finrank ℚ K:ℝ) * tablePair M D X Y := by
  have hd : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [finitePair,tablePair,table_arch T D hx hy,table_net T D hx hy,
    table_B T hx,table_R T hx,table_B T hy,table_R T hy]
  field_simp

end Reflection

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.table_net
#print axioms Reflection.table_normal
