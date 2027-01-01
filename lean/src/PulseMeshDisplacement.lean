import PulseMeshWindow
import PulseMeshPsi

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Reflection
variable {M : ℕ}

open MeasureTheory Chebyshev
variable {D : Mesh} {X : Profile ℕ}

theorem avg_integrable (hx : TableStep M D X) :
    IntegrableOn (fun v => avg M (tableSample X v) / v^2) (Set.Ico (1:ℝ) (D.z D.N)) := by
  have hi (a : ℕ) (ha : a ∈ Ico 1 M) := Mesh.intR (hx a ha) ()
  have h := (integrable_finsetSum _ hi).div_const ((M:ℝ)-1)
  refine (h.mono_measure (Measure.restrict_mono
    (show Set.Ico (1:ℝ) (D.z D.N) ⊆ Set.Ioi (0:ℝ) from
      fun _ hv => zero_lt_one.trans_le hv.1) le_rfl)).congr ?_
  filter_upwards with v
  simp only [avg,tableSample,← sum_div,div_right_comm _ (v^2)]

theorem unit_contact (hM : M.Prime) (h : D.z 0 = 1) (hx : TableStep M D X) :
    tableContact M D X (tableBit unitBand) =
      ∫ v in Set.Ico (1:ℝ) (D.z D.N), (ψ v - ψ (v/2)) *
        (avg M (tableSample X v) / v^2) := by
  let I := Set.Ico (1:ℝ) (D.z D.N)
  let f := fun v => avg M (tableSample X v) / v^2
  let g := fun (p : Nat.Primes) (r : ℕ) (v : ℝ) => dWindow ((p.val:ℝ)^(r+1)) v * f v
  have hg (p : Nat.Primes) (r : ℕ) (_ : r ∈ range D.M) :
      IntegrableOn (g p r) I := by
    let q := (p.val:ℝ)^(r+1)
    let s := {v : ℝ | q ≤ v/2}
    have hs : MeasurableSet s := measurableSet_le measurable_const (by fun_prop)
    have hi : IntegrableOn f I := avg_integrable hx
    refine ((hi.indicator (measurableSet_Ici (a:=q))).sub (hi.indicator hs)).congr ?_
    filter_upwards with v
    simp only [g,dWindow,sub_mul,ite_mul,one_mul,zero_mul,Pi.sub_apply,
      Set.indicator,Set.mem_Ici,s,Set.mem_ofPred_eq,q]
  have hp (p : Nat.Primes) (_ : p ∈ contributing M D) :
      IntegrableOn (fun v => Real.log p.val * ∑ r ∈ range D.M, g p r v) I :=
    (integrable_finsetSum _ (hg p)).const_mul _
  calc
    _ = ∫ v in I, ∑ p ∈ contributing M D,
        Real.log p.val * ∑ r ∈ range D.M, g p r v := by
      rw [tableContact,integral_finsetSum _ hp]
      apply sum_congr rfl
      intro p _
      rw [integral_const_mul,integral_finsetSum _ (hg p),sum_range_succ',unit_slice_zero hM h,
        add_zero]
      exact congrArg (Real.log p.val * ·) (sum_congr rfl (fun r _ => unit_slice hM h X p r))
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro v hv
      have hv' : 0 < v := zero_lt_one.trans_le hv.1
      dsimp only
      rw [psi_grid M h hv' hv.2,psi_grid M h (half_pos hv') ((half_lt_self hv').trans hv.2),
        ← sum_sub_distrib,sum_mul]
      apply sum_congr rfl
      intro p _
      rw [← mul_sub,← sum_sub_distrib,mul_assoc,sum_mul]
      rfl

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
#print axioms avg_integrable
#print axioms unit_contact
