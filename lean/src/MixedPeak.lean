import MixedCut

namespace Mixed366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

open Weighted93
variable {n a : ℕ}

theorem removeSmall (hpos : 0 < a) (hg : Nat.Full 3 a) (hh : tax a n < 10240) :
    ¬ 2 ∣ a ∧ ¬ 3 ∣ a ∧ n.factorization 3 ≤ 2 := by
  have hu : atTwo a < 14 := by
    by_contra! h
    have hx := (Nat.pow_le_pow_right (by decide : 0<2) h).trans
      (Nat.le_mul_of_pos_right (2^atTwo a) (by positivity : 0 < 3^atThree a n))
    exact hh.not_ge ((by decide : 10240 ≤ (2:ℕ)^14).trans hx)
  have hv : atThree a n < 9 := by
    by_contra! h
    have hx := (Nat.pow_le_pow_right (by decide : 0<3) h).trans
      (Nat.le_mul_of_pos_left (3^atThree a n) (by positivity : 0 < 2^atTwo a))
    exact hh.not_ge ((by decide : 10240 ≤ (3:ℕ)^9).trans hx)
  unfold atTwo at hu
  unfold atThree at hv
  have ha : a ≠ 0 → ¬2 ∣ a ∧ ¬3 ∣ a := by
    intro hz
    constructor
    · intro hd
      have h := Paired366.val_ge (p:=⟨2,Nat.prime_two⟩) hg hd hz
      change 3 ≤ a.factorization 2 at h
      simp [h] at hu
    · intro hd
      have h := Paired366.val_ge (p:=⟨3,Nat.prime_three⟩) hg hd hz
      change 3 ≤ a.factorization 3 at h
      simp [h] at hv
  exact ⟨(ha hpos.ne').1,(ha hpos.ne').2,by split_ifs at hv <;> omega⟩

theorem high_data (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hi : 2^910 ≤ weight (n+1)) :
    rest (n+1) < 10240 ∧ ¬ 2 ∣ n+1 ∧ ¬ 3 ∣ n+1 ∧ n.factorization 3 ≤ 2 := by
  have hh := high_cut hf hg hi (r:=10240) (by decide)
  exact ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (tax_pos _ _)) hh,
    removeSmall (Nat.succ_pos n) hg (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (rest_pos _)) hh)⟩

theorem high_orders (hr : rest a < 10240) {p : ℕ} (hp : Nat.Prime p) :
    a.factorization p < 6 := by
  by_contra! h
  have h' := rest_dvd a hp 76 ((extra_units _ (by omega : 4 ≤ a.factorization p)).2.1 h)
  exact hr.not_ge (((by decide : 10240 ≤ (2:ℕ)^76).trans
    (Nat.pow_le_pow_left hp.two_le 76)).trans (Nat.le_of_dvd (rest_pos a) h'))

end
end Mixed366
#print axioms Mixed366.removeSmall
#print axioms Mixed366.high_data
#print axioms Mixed366.high_orders
