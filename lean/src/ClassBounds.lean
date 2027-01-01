import ClassMass
import ClassCut
import ClassCoeff

namespace Class366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Mixed366 Real

open Weighted93
variable {n h : ℕ}

theorem divisible {n h : ℕ} (hn : 0<n) (he : n=3*h^2) (hf : Nat.Full 2 n) :
    27 ∣ n := by
  have d := CubeTail366.three_powerful hn hf (by omega)
  have h3 : 3 ∣ h^2 := by omega
  obtain ⟨k,hk⟩ := Nat.prime_three.dvd_of_dvd_pow h3
  exact ⟨k^2,by rw [he,hk]; ring⟩

theorem square_mass (hn : 0<n) (he : n=3*h^2)
    (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    mass (n+1) < 2^7444 ∧
    (n+1)^20*19^35 ≤ mass (n+1) ∧ weight (n+1)^10*19^4 ≤ mass (n+1) := by
  have a := mass_upper hn hf hg (.inr (divisible hn he hf)) true (fun _ => .inl ⟨h,he⟩)
  obtain ⟨x,y,z,hx,hy,hz,_,e,f⟩ := cube_full_factors (show 0<n+1 by omega) hg
  have k := coeff_min hn he hf hg hx hy hz e
  obtain ⟨u,w⟩ := joint_lower hx hy hz e f
  exact ⟨a,(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left k _)).trans u,
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left k _)).trans w⟩

theorem square_bounds (hn : 0<n) (he : n=3*h^2)
    (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    n+1 < 2^365 ∧ weight (n+1) < 2^743 := by
  obtain ⟨a,u,w⟩ := square_mass hn he hf hg
  constructor
  · by_contra! high
    exact a.not_ge ((by decide : 2^7444 ≤ ((2:ℕ)^365)^20*19^35).trans
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left high _)).trans u))
  · by_contra! high
    exact a.not_ge ((by decide : 2^7444 ≤ ((2:ℕ)^743)^10*19^4).trans
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left high _)).trans w))

theorem deeper_base {u : ℕ} (hn : 0<n) (hf : Nat.Full 2 n)
    (ha : n+1=u^3) (he : u=1+27*h^2) :
    n+1 < 2^373 ∧ u < 2^125 := by
  have hg : Nat.Full 3 (n+1) := ha.symm ▸ Paired366.power_full u 3
  have k : Small n := Or.inr ⟨u,3*h,ha,by rw [he];ring⟩
  have d : 27 ∣ n := by
    refine ⟨3*h^2+81*h^4+729*h^6,?_⟩
    apply Nat.add_right_cancel (m:=1)
    rw [ha,he]
    ring
  have b := (small_cut hn hf hg (.inr d) k).2
  refine ⟨b,?_⟩
  rw [ha] at b
  by_contra! high
  exact b.not_ge ((by decide : 2^373 ≤ ((2:ℕ)^125)^3).trans (Nat.pow_le_pow_left high _))

end
end Class366
#print axioms Class366.divisible
#print axioms Class366.square_mass
#print axioms Class366.square_bounds
#print axioms Class366.deeper_base
