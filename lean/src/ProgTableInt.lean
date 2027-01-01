import ProgBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {D : Mesh} {X Y : Profile ℕ}

/-- Numerator of the positive orientation, evaluated at the high frequency. -/
def upShift (M : ℕ) (X Y : Profile ℕ) (p : Nat.Primes) (r : ℕ) (v : ℝ) :=
  along M p (r+1) (tableSample X (v / (p.val:ℝ)^(r+1))) (tableSample Y v)

theorem average_int (f : ℕ → ℝ → ℝ)
    (h : ∀ a ∈ Ico 1 M, IntegrableOn (fun v => f a v / v^2) (Set.Ioi (0:ℝ))) :
    IntegrableOn (fun v => avg M (fun a => f a v) / v^2) (Set.Ioi (0:ℝ)) := by
  have hi : ∀ a ∈ Ico 1 M, Integrable (fun v => f a v / v^2)
      (volume.restrict (Set.Ioi (0:ℝ))) := h
  refine ((integrable_finsetSum _ hi).div_const ((M:ℝ)-1)).congr ?_
  filter_upwards with v
  simp only [avg,← sum_div,div_right_comm _ (v^2)]

theorem cross_int (hx : TableStep M D X) (hy : TableStep M D Y)
    {q : ℝ} (hq : 0 < q) {a b : ℕ} (ha : a ∈ Ico 1 M) (hb : b ∈ Ico 1 M) :
    IntegrableOn (fun v => tableSample X (v/q) a * tableSample Y v b / v^2)
      (Set.Ioi (0:ℝ)) := by
  refine (corr_freq_integrable hy hx hb ha (inv_pos.mpr hq)).congr_fun ?_ measurableSet_Ioi
  intro v _
  dsimp only [tableSample]
  rw [div_eq_inv_mul v q,mul_comm]

theorem independent_int (hx : TableStep M D X) (hy : TableStep M D Y)
    {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun v => avg M (tableSample X (v/q)) * avg M (tableSample Y v) / v^2)
      (Set.Ioi (0:ℝ)) := by
  have hu (x y : ℕ → ℝ) :
      avg M x * avg M y = avg M (fun a => avg M (fun b => x a * y b)) := by
    simp only [avg, ← mul_sum, ← sum_div, ← sum_mul]
    ring
  simp_rw [hu]
  exact average_int _ (fun _ ha => average_int _ (fun _ hb => cross_int hx hy hq ha hb))

theorem column_index (hm : M.Prime) (p : Nat.Primes) (hp : p.val ≠ M)
    (r : ℕ) {a : ℕ} (ha : a ∈ Ico 1 M) : p.val^r * a % M ∈ Ico 1 M := by
  have hc : M.Coprime (p.val^r) := ((Nat.coprime_primes hm p.prop).mpr (Ne.symm hp)).pow_right r
  refine mem_Ico.mpr ⟨Nat.pos_of_ne_zero ?_,Nat.mod_lt _ hm.pos⟩
  intro he
  rcases hm.dvd_mul.mp (Nat.dvd_of_mod_eq_zero he) with h|h
  · exact hm.coprime_iff_not_dvd.mp hc h
  · exact Nat.not_dvd_of_pos_of_lt (mem_Ico.mp ha).1 (mem_Ico.mp ha).2 h

theorem upShift_int (hm : M.Prime) (hx : TableStep M D X) (hy : TableStep M D Y)
    (p : Nat.Primes) (r : ℕ) :
    IntegrableOn (fun v => upShift M X Y p r v / v^2) (Set.Ioi (0:ℝ)) := by
  have hq : 0 < (p.val:ℝ)^(r+1) := pow_pos (zero_lt_one.trans (Read366.pgt p)) _
  by_cases hp : p.val = M
  · simp only [upShift,along,ite_eq_left hp]
    exact independent_int hx hy hq
  · simp only [upShift,along,ite_eq_right hp]
    refine average_int (fun a v => tableSample Y v (p.val^(r+1)*a%M) *
      tableSample X (v/(p.val:ℝ)^(r+1)) a) ?_
    intro a ha
    refine (cross_int hx hy hq ha (column_index hm p hp (r+1) ha)).congr_fun ?_ measurableSet_Ioi
    intro v _
    dsimp only
    rw [mul_comm (tableSample X _ _)]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms upShift
#print axioms average_int
#print axioms cross_int
#print axioms independent_int
#print axioms column_index
#print axioms upShift_int
