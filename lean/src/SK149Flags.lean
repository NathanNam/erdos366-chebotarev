import SK149Stages

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8100

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

variable (T : Family E) (Y : System E (Module.finrank ℚ E) n)
  (t : (E →ₐ[ℚ] ℂ) → P → ℝ) (st : ℕ → Stage d)

theorem flagZero (b : Stage d) (p : Nat.Primes) (v : PPlace E p.val)
    (h : (b.family p v).w = 0) : graphFlag d b p v = 0 := by
  have eq (j : Coord n S) : w d b p v j = 0 := by
    cases j <;> simp [w,h]
  simp [graphFlag,eq]

/-- The finite supporting set for the determinant may vary with k. Only the
weight support needs to be fixed when taking the flag limit. -/
theorem sumFlags (hr : Realizes d T Y t st) (hw : Wdata x y T) (hf : FlagLimit d T st) :
    Tendsto (fun k => graphFlags d (st k)) atTop
      (𝓝 ((Module.finrank ℚ E:ℝ) * ∑' p, metricFlags T n p)) := by
  obtain ⟨s,hs⟩ := hw.2
  let term := fun (k : ℕ) (p : Nat.Primes) =>
    ∑ v : PPlace E p.val, v.place.weight * graphFlag d (st k) p v
  have aux (k : ℕ) : graphFlags d (st k) = (Module.finrank ℚ E:ℝ) * ∑ p ∈ s, term k p := by
    apply congrArg ((Module.finrank ℚ E:ℝ) * ·)
    change ∑ p ∈ (st k).pr, term k p = ∑ p ∈ s, term k p
    trans ∑' p, term k p
    · symm
      apply tsum_eq_sum
      intro p hp
      apply Finset.sum_eq_zero
      intro v _
      rw [flagZero d _ p v (((hr.outside k).2 p hp v).1),mul_zero]
    · apply tsum_eq_sum
      intro p hp
      apply Finset.sum_eq_zero
      intro v _
      rw [flagZero d _ p v (by rw [hr.family k];exact hs p hp v),mul_zero]
  have out (p : Nat.Primes) (hp : p ∉ s) : flags T n p = 0 := by
    unfold flags
    apply Finset.sum_eq_zero
    intro v _
    simp [flagSum, hs p hp v]
  simp only [aux,metricFlags_eq,tsum_eq_sum out]
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro p _
  exact tendsto_finsetSum _ fun v _ => (hf p v).const_mul _

end
end Erdos366.Skeleton.Neutral
