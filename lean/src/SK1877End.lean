import SK1876End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.BatchGate Erdos366.Skeleton.Prime
open Erdos366.UniformStep (grain log_large)
open Real
open scoped NumberField
set_option maxHeartbeats 2600000

theorem hit1877 {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (rise : logSum {(1 : Gal(E/ℚ))} x < logSum {(1 : Gal(E/ℚ))} y) :
    ∃ p : ℕ, p.Prime ∧ Split E p ∧ x < p ∧ (p:ℝ) ≤ y := by
  by_contra no
  apply rise.ne
  unfold logSum
  refine Finset.sum_subset ?_ ?_
  · intro p h
    obtain ⟨hx',hp⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.range_mono
      (Nat.add_le_add_right (Nat.floor_mono hxy) 1) hx',hp⟩
  · intro p hy h
    obtain ⟨hy',hp⟩ := Finset.mem_filter.mp hy
    have up : (p:ℝ) ≤ y := (Nat.le_floor_iff (hx.trans hxy)).mp
      (Nat.le_of_lt_succ (Finset.mem_range.mp hy'))
    have lo : x < (p:ℝ) := by
      by_contra! le
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_floor le)),hp⟩)
    have zero : coefficient {(1 : Gal(E/ℚ))} p = 0 := by
      by_contra ne
      exact no ⟨p,hp,split1876 ⟨p,hp⟩ ne,lo,up⟩
    rw [zero,zero_mul]

omit [IsGalois ℚ E] in
theorem rise1877 {c C B u ξ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (est : Estimates {(1 : Gal(E/ℚ))} c C B)
    (low : log 2 ≤ u) (pos : 0 ≤ ξ) (small : ξ ≤ 1)
    (room : ((1 + exp 1)*C) * (exp u * exp (-c * √u)) <
      (Module.finrank ℚ E:ℝ)⁻¹ * (exp u * (exp ξ - 1))) :
    logSum {(1 : Gal(E/ℚ))} (exp u) < logSum {(1 : Gal(E/ℚ))} (exp (u + ξ)) := by
  have hx : 2 ≤ exp u := (log_le_iff_le_exp (by norm_num)).mp low
  have step : u ≤ u + ξ := le_add_of_nonneg_right pos
  have hy := hx.trans (exp_le_exp.mpr step)
  have a := (abs_le.mp (est.1 (exp u) hx)).2
  have b := (abs_le.mp (est.1 (exp (u+ξ)) hy)).1
  simp only [Finset.card_singleton,Nat.cast_one,one_div,log_exp] at a b
  have err : exp (-c * √(u+ξ)) ≤ exp (-c * √u) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sqrt_le_sqrt step) (neg_nonpos.mpr hc.le))
  have cost : C * (exp (u+ξ) * exp (-c * √(u+ξ))) ≤
      C * (exp u * exp 1 * exp (-c * √u)) := by
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr small) (exp_pos _).le)
        err (exp_pos _).le (by positivity)) hC.le
  rw [exp_add] at b cost ⊢
  linarith only [a,b,cost,room]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.hit1877
#print axioms Erdos366.Skeleton.Neutral.rise1877
