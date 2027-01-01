import Volume78
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Algebra.Module.ZLattice.Basic

namespace Erdos366.AlphabetVolume
open MeasureTheory Metric Module Real
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]

/-- In a Euclidean lattice a smaller ball is covered by the cells of all
points of the lattice in the original ball. -/
theorem cell_cover (B : Basis ι ℝ E) (R y : ℝ)
    (cell : ∀ x ∈ ZSpan.fundamentalDomain B, ‖x‖ ≤ R*y) :
    ∃ s : Finset E, (∀ v ∈ s, v ∈ Submodule.span ℤ (Set.range B) ∧ ‖v‖ ≤ R) ∧
      volume (closedBall (0:E) (R*(1-y))) ≤
        s.card * volume (ZSpan.fundamentalDomain B) := by
  classical
  let : ProperSpace E := FiniteDimensional.proper_real E
  let s := (ZSpan.setFinite_inter B (isBounded_closedBall (x := (0:E)) (r := R))).toFinset
  have mem (v : E) : v ∈ s ↔ ‖v‖ ≤ R ∧ v ∈ Submodule.span ℤ (Set.range B) := by
    simp only [s,Set.Finite.mem_toFinset,Set.mem_inter_iff,mem_closedBall,dist_zero_right,
      SetLike.mem_coe]
  refine ⟨s,fun v hv => ((mem v).mp hv).symm,?_⟩
  let F := ZSpan.fundamentalDomain B
  let U (v : E) := (fun x => x + -v) ⁻¹' F
  have sub : closedBall (0:E) (R*(1-y)) ⊆ ⋃ v ∈ s, U v := by
    intro x hx
    rw [mem_closedBall,dist_zero_right] at hx
    let v := ZSpan.floor B x
    have z := ZSpan.fract_mem_fundamentalDomain B x
    have hv : ‖(v:E)‖ ≤ R := by
      have a : x - ZSpan.fract B x = (v:E) := by rw [ZSpan.fract_apply,sub_sub_cancel]
      rw [← a]
      refine (norm_sub_le _ _).trans ?_
      linarith only [hx,cell _ z]
    exact Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr
      ⟨(mem _).mpr ⟨hv,v.property⟩,by
        change x + -(v:E) ∈ ZSpan.fundamentalDomain B
        rw [← sub_eq_add_neg]
        exact z⟩⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le s U).trans ?_)
  have tr (v : E) : volume (U v) = volume F := measure_preimage_add_right volume (-v) F
  simp only [tr,Finset.sum_const,nsmul_eq_mul,F,le_refl]

/-- Count the points in the full closed ball from the size and volume of one
fundamental cell. No count or volume estimate for the inner ball is assumed. -/
theorem lattice_count [Nontrivial E] (B : Basis ι ℝ E) (k : ℕ) (hk : 0 < k)
    (dim : finrank ℝ E = 2*k) (R D w z y t : ℝ) (hr : 0 ≤ R)
    (hy : y ≤ 1) (loss : 2*(k:ℝ)*y ≤ 1/2)
    (radius : π * R^2 * exp 1 = (k:ℝ) * exp (2*w + D + 2*z))
    (cell : ∀ x ∈ ZSpan.fundamentalDomain B, ‖x‖ ≤ R*y)
    (covol : volume (ZSpan.fundamentalDomain B) ≤ ENNReal.ofReal (exp (k*D)))
    (margin : log (2*(k:ℝ)) + 1 + t ≤ 2*(k:ℝ)*z) :
    ∃ s : Finset E, (∀ v ∈ s, v ∈ Submodule.span ℤ (Set.range B) ∧ ‖v‖ ≤ R) ∧
      exp (2*(k:ℝ)*w) * exp t ≤ s.card := by
  obtain ⟨s,good,h⟩ := cell_cover B R y cell
  refine ⟨s,good,count_from_inner_ball k _ hk π R D w z y t pi_pos hy loss radius ?_ margin⟩
  have r0 := mul_nonneg hr (sub_nonneg.mpr hy)
  have h' := h.trans (mul_le_mul_right covol (s.card:ENNReal))
  have u : (R*(1-y))^(2*k) * (π^k/(k.factorial:ℝ)) ≤ (s.card:ℝ)*exp (k*D) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [InnerProductSpace.volume_closedBall_of_dim_even dim,dim] at h'
    rwa [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow r0,
      ENNReal.ofReal_mul (Nat.cast_nonneg s.card),ENNReal.ofReal_natCast]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at u
  rwa [mul_comm (π^k)]

end Erdos366.AlphabetVolume
#print axioms Erdos366.AlphabetVolume.cell_cover
#print axioms Erdos366.AlphabetVolume.lattice_count
