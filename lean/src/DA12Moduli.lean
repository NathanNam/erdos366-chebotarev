import DA12Grid

namespace Erdos366.Phases
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Real

/-- Index none is the large disjointness period. -/
abbrev Circles (k : ℕ) := Option (Fin (k+1))

def moduli (k h N : ℕ) : Circles k → ℕ
  | none => h^2
  | some s => (s.val+1)*N+1

theorem moduli_pos {k h N : ℕ} (hh : 0 < h) (i : Circles k) :
    0 < moduli k h N i := by
  cases i <;> simp only [moduli] <;> positivity

theorem symbols {k N a b : ℕ} (mult : k.factorial ∣ N) (hab : a < b) (hb : b ≤ k) :
    Nat.Coprime ((a+1)*N+1) ((b+1)*N+1) := by
  apply Nat.coprime_of_dvd'
  intro p _ ha ht
  have eq : (b+1)*((a+1)*N+1) = (a+1)*((b+1)*N+1) + (b-a) := by
    have h : a+(b-a)=b := by omega
    nlinarith only [h]
  have d : p ∣ b-a := by
    apply (Nat.dvd_add_iff_right (ht.mul_left (a+1))).mpr
    rw [← eq]
    exact ha.mul_left (b+1)
  have dn := (d.trans (Nat.dvd_factorial (by omega) (show b-a ≤ k by omega))).trans mult
  exact (Nat.dvd_add_iff_right (dn.mul_left (a+1))).mpr ha

/-- Only the two divisibilities of N are needed. -/
theorem coprime_family {k h N : ℕ} (dh : h ∣ N) (dk : k.factorial ∣ N) :
    Pairwise fun i j => Nat.Coprime (moduli k h N i) (moduli k h N j) := by
  have star (s : Fin (k+1)) : Nat.Coprime (h^2) ((s.val+1)*N+1) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.of_dvd_left dh
    rw [add_comm, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right _
  intro i j ne
  match i,j with
  | none,none => exact False.elim (ne rfl)
  | none,some s => exact star s
  | some s,none => exact (star s).symm
  | some a,some b =>
    have neq : a.val ≠ b.val := fun he => ne (congrArg some (Fin.ext he))
    rcases lt_or_gt_of_ne neq with hlt|hlt
    · exact symbols dk hlt (by omega)
    · exact (symbols dk hlt (by omega)).symm

end
end Erdos366.Phases
