import KernelUpper
import KernelSmall
import KernelReject
import KernelFourThree
import KernelResidue

namespace Kernel366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

variable {n u c d t : ℕ}

theorem boundaries (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3)
    (hc : c=1 ∨ c=3) (hl : 7≤d) (hd : d%6=1)
    (eq : u^2+u+1=c*d^3*t^2) :
    4099 ≤ d ∧ (2^150 ≤ u → 65539 ≤ d) := by
  have hg : Nat.Full 3 (n+1) := he.symm ▸ Paired366.power_full u 3
  have hi : u<2^152 := by
    have hu : u^3<2^456 := he ▸ (show n+1<2^456 from lt_of_le_of_lt (le_max_left _ _)
      (Consecutive366.uniform (Nat.succ_pos n) hn (.inl rfl) hg hf))
    by_contra! ht
    exact hu.not_ge ((by decide : (2:ℕ)^456≤(2^152)^3).trans (Nat.pow_le_pow_left ht 3))
  have ht : 0<t := by
    by_contra! h
    rw [show t=0 by omega] at eq
    simp at eq
  have h : (2*u+1)^2+3=c*d^3*(2*t)^2 := by
    rw [mul_pow,← mul_assoc, mul_right_comm (c*d^3), ← eq]
    ring
  have run {a b L : ℕ} (ha : a≤d) (hb : d<b) (hu : L<2*u+1)
      (cover : Covers L a b) : False := by
    have z := cover ha hb hd hc hu (by omega) (by omega) (by omega) h
    rw [show (2*u+1)/2=u by omega] at z
    exact reject hn hf he z
  have a : 4099 ≤ d := le_of_not_gt (fun z => run hl z (by omega) coverSmall)
  exact ⟨a,fun hu => le_of_not_gt (fun z => run a z (by omega) coverUpper)⟩

theorem size_kernel (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3)
    (hc : c=1 ∨ c=3) (hs : Squarefree d) (hp : ∀ p ∈ d.primeFactors, p%3=1)
    (eq : u^2+u+1=c*d^3*t^2) :
    4099 ≤ d ∧ (2^150 ≤ u → 65539 ≤ d) := by
  obtain ⟨hl,hd⟩ := lower hn hf he hc hs hp eq
  exact boundaries hn hf he hc hl hd eq

end Kernel366
#print axioms Kernel366.boundaries
#print axioms Kernel366.size_kernel
