import CorrCells

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open GainLink.Packet Finset Filter MeasureTheory Spectral93
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace Corr
open BandArch

def intervalSample (a b x : ℝ) : ℝ → ℝ :=
  (Set.Ioc a b).indicator (fun _ => x)

def fn (D : Mesh) (x : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ range D.N, intervalSample (cellLeft D.z i) (cellRight D.z i) (x i) t

theorem sample_product {u : ℝ} (hu : 0 < u) (a b c d x y t : ℝ) :
    intervalSample a b x t * intervalSample c d y (t/u) =
      intervalSample (max a (u*c)) (min b (u*d)) (x*y) t := by
  have he : t ∈ Set.Ioc (max a (u*c)) (min b (u*d)) ↔
      t ∈ Set.Ioc a b ∧ t/u ∈ Set.Ioc c d := by
    simp only [Set.mem_Ioc,max_lt_iff,le_min_iff,lt_div_iff₀ hu,div_le_iff₀ hu,
      mul_comm c u,mul_comm d u]
    exact and_and_and_comm
  unfold intervalSample
  simp only [Set.indicator,he]
  split_ifs <;> simp_all

theorem sample_integrable (a b x : ℝ) :
    Integrable (intervalSample a b x) := by
  unfold intervalSample
  exact (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))

theorem sample_integral (a b x : ℝ) :
    (∫ t : ℝ, intervalSample a b x t) = x * max 0 (b-a) := by
  unfold intervalSample
  rw [integral_indicator_const _ measurableSet_Ioc,Real.volume_real_Ioc,smul_eq_mul,
    mul_comm,max_comm]

theorem corr_integral (D : Mesh) (x y : ℕ → ℝ) {u : ℝ} (hu : 0 < u) :
    Integrable (fun t : ℝ => fn D x t * fn D y (t/u)) ∧
      (∫ t : ℝ, fn D x t * fn D y (t/u)) = corr D x y u := by
  let H (i j : ℕ) := intervalSample (max (cellLeft D.z i) (u * cellLeft D.z j))
      (min (cellRight D.z i) (u * cellRight D.z j)) (x i * y j)
  have hi (i j : ℕ) (_ : j ∈ range D.N) : Integrable (H i j) := sample_integrable ..
  have hj (i : ℕ) (_ : i ∈ range D.N) :
      Integrable (fun t => ∑ j ∈ range D.N, H i j t) := integrable_finsetSum _ (hi i)
  have he : (fun t : ℝ => fn D x t * fn D y (t/u)) =
      fun t => ∑ i ∈ range D.N, ∑ j ∈ range D.N, H i j t := by
    funext t
    unfold fn H
    simp_rw [sum_mul,mul_sum,sample_product hu]
  simp only [he]
  refine ⟨integrable_finsetSum _ hj,?_⟩
  rw [integral_finsetSum _ hj]
  unfold corr gridSum
  refine sum_congr rfl fun i hi' => ?_
  rw [integral_finsetSum _ (hi i)]
  refine sum_congr rfl fun j hj' => ?_
  rw [ov_row D i j u hu (mem_range.mp hi') (mem_range.mp hj')]
  exact sample_integral ..

end Corr
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms sample_product
#print axioms sample_integrable
#print axioms sample_integral
#print axioms corr_integral
