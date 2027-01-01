import DA12Round

namespace Erdos366.Phases
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Real

variable {ι : Type} [Fintype ι]

/-- Full product bound for the number of grid units used. -/
def cutoff (H : ℕ) (m : ι → ℕ) := (2*H+1)*∏ i, m i

/-- A single increasing list works at every period, with explicit
natural quotients and errors. The length H and the alphabet are finite
and may both vary. No primality or one-sided error is required. -/
theorem simultaneous {H : ℕ} {m : ι → ℕ} {R : ι → ℝ} {τ ξ g : ℝ}
    (pos : ∀ i, 0 < m i) (pair : Pairwise fun i j => Nat.Coprime (m i) (m j))
    (ht : 0 < τ) (hs : ξ < τ) (space : g ≤ τ*(↑(∏ i, m i):ℝ))
    (small : (cutoff H m:ℝ)*ξ ≤ τ) (near : ∀ i, |R i - τ*m i| ≤ ξ)
    (x : Fin H → ι → ℝ) (ph : ∀ j i, 0 ≤ x j i ∧ x j i < R i) :
    ∃ n : Fin H → ℕ, (∀ j, g < τ*n j ∧ n j < cutoff H m) ∧
      (∀ j l, j < l → τ*n j + g < τ*n l) ∧
      ∀ j i, ∃ q : ℕ, q ≤ n j ∧ n j = ⌊x j i/τ⌋₊ + q*m i ∧
        |τ*n j - (x j i + q*R i)| < 2*τ := by
  choose r hr eq using fun j => grid pos pair (fun i => ⌊x j i/τ⌋₊)
  let M := ∏ i, m i
  let n := fun j : Fin H => 2*(j.val+1)*M+r j
  obtain ⟨size,gap⟩ := stride hr
  refine ⟨n,fun j => ⟨space.trans_lt (mul_lt_mul_of_pos_left ?_ ht),(size j).2⟩,?_,?_⟩
  · exact_mod_cast (size j).1
  · intro j l hj
    have h : (n j:ℝ)+M < n l := by exact_mod_cast gap j l hj
    linarith only [mul_lt_mul_of_pos_left h ht,show g ≤ τ*M from space]
  · intro j i
    obtain ⟨ha,fine⟩ := digit ht hs (near i) (ph j i).1 (ph j i).2
    obtain ⟨q,hq,qn⟩ := quotient (j := j.val) (pos i)
      (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (hr j) ha (eq j i)
    exact ⟨q,qn,hq,phase_error hq (qn.trans (size j).2.le) (near i) fine small⟩

end
end Erdos366.Phases
