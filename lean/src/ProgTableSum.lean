import ProgTableSlice
import ProgBack

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {D : Mesh} {X Y : Profile ℕ}

theorem upShift_sum (hm : M.Prime) (D : Mesh) (X Y : Profile ℕ) (v : ℝ) :
    (∑ p ∈ contributing M D, Real.log p.val * ∑ r ∈ range D.M, upShift M X Y p r v) =
    oriented M D X Y v := by
  simp only [upShift, along_column hm, oriented,response,meshSum,avg,tableSample,Nat.cast_pow,
    ← sum_div,← mul_div_assoc]
  congr 1
  simp only [mul_sum]
  rw [sum_comm (s:=Ico 1 M)]
  apply sum_congr rfl
  intro p _
  rw [sum_comm (s:=Ico 1 M)]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro b _
  rw [mul_left_comm]

theorem pairShift_sum (hm : M.Prime) (D : Mesh) (X Y : Profile ℕ) (v : ℝ) :
    (∑ p ∈ contributing M D, Real.log p.val * ∑ r ∈ range D.M, pairShift M X Y p r v) =
      (oriented M D X Y v + oriented M D Y X v) / v^2 := by
  simp only [pairShift, ← sum_div, ← mul_div_assoc,sum_add_distrib,mul_add,upShift_sum hm]

theorem pairShift_total (hm : M.Prime) (h : D.z 0 = 1)
    (hx : TableStep M D X) (hy : TableStep M D Y) :
    IntegrableOn (fun v => (oriented M D X Y v + oriented M D Y X v) / v^2)
       (Set.Ico (1:ℝ) (D.z D.N)) ∧
    (∑ p ∈ contributing M D, Real.log p.val * ∑ r ∈ range D.M, tableSlice M D X Y p (r+1)) =
       ∫ v in Set.Ico (1:ℝ) (D.z D.N), (oriented M D X Y v + oriented M D Y X v) / v^2 := by
  let I := Set.Ico (1:ℝ) (D.z D.N)
  have hg (p : Nat.Primes) (r : ℕ) (_ : r ∈ range D.M) :
      IntegrableOn (pairShift M X Y p r) I := pairShift_int hm hx hy p r
  have hp (p : Nat.Primes) (_ : p ∈ contributing M D) :
      IntegrableOn (fun v => Real.log p.val * ∑ r ∈ range D.M, pairShift M X Y p r v) I :=
    (integrable_finsetSum _ (hg p)).const_mul _
  simp_rw [← pairShift_sum hm]
  refine ⟨integrable_finsetSum _ hp,?_⟩
  rw [integral_finsetSum _ hp]
  apply sum_congr rfl
  intro p _
  rw [integral_const_mul,integral_finsetSum _ (hg p)]
  exact congrArg (Real.log p.val * ·) (sum_congr rfl (fun r _ => slice_succ h hx hy p r))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms upShift_sum
#print axioms pairShift_sum
#print axioms pairShift_total
