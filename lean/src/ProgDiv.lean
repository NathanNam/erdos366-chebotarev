import ProgBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Chebyshev
open scoped Classical ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {D : Mesh}

/-- Below the mesh endpoint the cumulative prime-power mass is exact. -/
theorem mesh_prefix_mass (M : ℕ) (h : D.z 0 = 1) {n : ℕ} (hl : (n:ℝ) < D.z D.N) :
    meshSum M D (fun q => if q ≤ n then (1:ℝ) else 0) =
      ∑ m ∈ range (n+1), Λ m := by
  by_cases hn : n = 0
  · subst n
    have hp (p : Nat.Primes) (r : ℕ) : ¬ p.val^(r+1) ≤ 0 :=
      not_le.mpr (pow_pos p.prop.pos _)
    simp only [meshSum,hp,ite_false,sum_const_zero,mul_zero]
    simp
  have H := psi_grid M h (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hl
  rw [psi_eq_sum_Icc, Nat.floor_natCast, ← Nat.range_succ_eq_Icc_zero] at H
  simpa only [meshSum, ← Nat.cast_pow, Nat.cast_le] using H.symm

/-- Consecutive prefixes isolate the von Mangoldt weight of one integer. -/
theorem mesh_atom_mass (M : ℕ) (h : D.z 0 = 1) {n : ℕ} (hl : (n:ℝ) < D.z D.N) :
    meshSum M D (fun q => if q = n then (1:ℝ) else 0) = Λ n := by
  cases n with
  | zero =>
    have H := mesh_prefix_mass M h hl
    simpa using H
  | succ n =>
    have hn : (n:ℝ) < D.z D.N := lt_trans (by norm_num) hl
    have H : meshSum M D (fun q => if q ≤ n + 1 then (1:ℝ) else 0) -
        meshSum M D (fun q => if q ≤ n then (1:ℝ) else 0) = Λ (n+1) := by
      rw [mesh_prefix_mass M h hl, mesh_prefix_mass M h hn,
        sum_range_succ (f := fun q => Λ q) (n+1),add_sub_cancel_left]
    rw [← H]
    have e (q : ℕ) : (if q = n+1 then (1:ℝ) else 0) =
        (if q ≤ n+1 then (1:ℝ) else 0) - (if q ≤ n then (1:ℝ) else 0) := by
      split_ifs <;> first | omega | norm_num
    simp only [meshSum,e,sum_sub_distrib,mul_sub]

/-- The mesh acts as a finite von Mangoldt sum on any supported real weight. -/
theorem mesh_supported (M : ℕ) (h : D.z 0 = 1) {n : ℕ} (hl : (n:ℝ) < D.z D.N)
    (f : ℕ → ℝ) (hf : ∀ q, n < q → f q = 0) :
    meshSum M D f = ∑ q ∈ range (n+1), Λ q * f q := by
  have hF (q : ℕ) : f q = ∑ m ∈ range (n+1), (if q = m then (1:ℝ) else 0) * f m := by
    by_cases hq : q ≤ n
    · simp [Nat.lt_succ_of_le hq]
    · have h' : ¬ q < n+1 := by omega
      simp [h',hf q (by omega)]
  have hat (q : ℕ) (hq : q ∈ range (n+1)) : meshSum M D
      (fun m => if m = q then (1:ℝ) else 0) = Λ q :=
    mesh_atom_mass M h ((Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hq))).trans_lt hl)
  calc
    _ = meshSum M D (fun q => ∑ m ∈ range (n+1), (if q = m then (1:ℝ) else 0) * f m) :=
      congrArg (meshSum M D) (funext hF)
    _ = ∑ m ∈ range (n+1), meshSum M D (fun q => if q = m then (1:ℝ) else 0) * f m := by
      unfold meshSum
      simp only [sum_mul]
      rw [sum_comm (s := range (n+1)) (t := contributing M D)]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm (s := range D.M),mul_sum]
      refine sum_congr rfl fun m _ => ?_
      simp only [mul_sum,sum_mul,mul_assoc]
    _ = _ := sum_congr rfl (fun q hq => by rw [hat q hq])

theorem mesh_divisors (M : ℕ) {D : Mesh} (h : D.z 0 = 1) {n : ℕ} (hn : 0 < n)
    (hl : (n:ℝ) < D.z D.N) :
    meshSum M D (fun q => if q ∣ n then (1:ℝ) else 0) = Real.log n := by
  have hdiv : (range (n+1)).filter (fun m => m ∣ n) = n.divisors := by
    ext m
    rw [mem_filter,mem_range,Nat.mem_divisors]
    exact ⟨fun e => ⟨e.2, hn.ne'⟩, fun e =>
      ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn e.1),e.1⟩⟩
  rw [mesh_supported M h hl _ (by
    intro q hq
    exact ite_eq_right (Nat.not_dvd_of_pos_of_lt hn hq)), ← ArithmeticFunction.vonMangoldt_sum,
    ← hdiv,sum_filter]
  simp

theorem mesh_factorial (M : ℕ) {D : Mesh} (h : D.z 0 = 1) {n : ℕ}
    (hl : (n:ℝ) < D.z D.N) :
    meshSum M D (fun q => ((n / q : ℕ):ℝ)) = Real.log (Nat.factorial n) := by
  rw [PulsePNT.logFact_weights]
  exact mesh_supported M h hl _ (fun _ hq => by simp only [Nat.div_eq_of_lt hq,Nat.cast_zero])

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms mesh_prefix_mass
#print axioms mesh_atom_mass
#print axioms mesh_supported
#print axioms mesh_divisors
#print axioms mesh_factorial
