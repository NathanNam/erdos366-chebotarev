import KernelSquareOrder
namespace Kernel366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

set_option maxRecDepth 8000
open Odd366

/-- The second factor divided by three at u−1=3·2^149. -/
def cof149 : ℕ := (2^149+1)^3 - (2^149)^3

def seed149 : ℕ :=
  346637166326904376306742394628262024178428073253800616392214761423423160961013180997240763

theorem cert149 : squarings seed149 cof149 100 + 1 = cof149 := by
  decide +kernel

theorem exclude149 {u n : ℕ} (hn : 0<n) (hf : Nat.Full 2 n)
    (he : n+1=u^3) (hu : u-1=3*2^149) : False := by
  obtain ⟨p,_,hp,_,_,_,hd,_⟩ := (all_cubes hn hf he).1
  have eq : u^2+u+1=3*cof149 := by
    rw [show u=3*2^149+1 by omega]
    decide +kernel
  rw [eq] at hd
  have h7 := hp.2.1
  have hd' : ¬p ∣ 3 := fun h => (show 3 < p by omega).not_ge (Nat.le_of_dvd (by decide) h)
  have d := ((hp.1.coprime_iff_not_dvd.mpr hd').pow_left 3).dvd_of_dvd_mul_left hd
  have h := order_bound cert149 (show 2<p by omega)
    ((dvd_pow_self p (by decide : 3≠0)).trans d)
  exact (by decide : ¬ ((2:ℕ)^101)^3 ≤ cof149)
    ((Nat.pow_le_pow_left h 3).trans (Nat.le_of_dvd (by decide) d))

theorem exclude150 {u n : ℕ} (hn : 0<n) (hf : Nat.Full 2 n)
    (he : n+1=u^3) (hu : u-1=3*2^150) : False := by
  have eq : n = (3*2^150+1)^3-1 := by
    rw [show u=3*2^150+1 by omega] at he
    omega
  have h := hf 7 (Nat.mem_primeFactors.mpr ⟨by decide,by rw [eq];decide,hn.ne'⟩)
  rw [eq] at h
  exact (by decide : ¬ (7:ℕ)^2 ∣ (3*2^150+1)^3-1) h

end Kernel366
#print axioms Kernel366.cert149
#print axioms Kernel366.exclude149
#print axioms Kernel366.exclude150
