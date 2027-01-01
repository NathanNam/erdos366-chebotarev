import MixedPeak
import MixedBlocks

namespace Mixed366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

open Weighted93 Finset
variable {a n : ℕ}

theorem high_deep (hr : rest a < 10240) : deep a = 1 := by
  unfold deep pack
  apply prod_eq_one
  intro p hp
  have h := high_orders hr (Nat.prime_of_mem_primeFactors hp)
  simp [Nat.not_le.mpr h]

theorem shape_arithmetic {x y z a : ℕ} (h2 : ¬2 ∣ a) (h3 : ¬3 ∣ a)
    (h : a=x^3*y^4*z^5) (hy : 0<y) (hz : 0<z) (limit : y^5*z^4 < 10240) :
    (y=1 ∧ (z=1 ∨ z=5 ∨ z=7)) ∨ (y=5 ∧ z=1) := by
  have yd : y ∣ a := by
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self y (by decide : 4≠0)) _) _
  have zd : z ∣ a := by
    rw [h]
    exact dvd_mul_of_dvd_right (dvd_pow_self z (by decide : 5≠0)) _
  have y2 : ¬2 ∣ y := fun u => h2 (u.trans yd)
  have z2 : ¬2 ∣ z := fun u => h2 (u.trans zd)
  have y3 : ¬3 ∣ y := fun u => h3 (u.trans yd)
  have z3 : ¬3 ∣ z := fun u => h3 (u.trans zd)
  have yb : y < 7 := by
    by_contra! h7
    exact limit.not_ge (((by decide : 10240 ≤ (7:ℕ)^5).trans (Nat.pow_le_pow_left h7 _)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hz _)))
  have zb : z < 11 := by
    by_contra! h11
    exact limit.not_ge (((by decide : 10240 ≤ (11:ℕ)^4).trans (Nat.pow_le_pow_left h11 _)).trans
      (Nat.le_mul_of_pos_left _ (pow_pos hy _)))
  rcases (show y=1 ∨ y=5 by omega) with h1|h5
  · exact Or.inl ⟨h1,by omega⟩
  · refine Or.inr ⟨h5,?_⟩
    by_contra hu
    exact limit.not_ge ((by decide : (10240:ℕ) ≤ 5^5*2^4).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left h5.ge _) (Nat.pow_le_pow_left (by omega : 2 ≤ z) _)))

theorem top_shapes (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hi : 2^910 ≤ weight (n+1)) :
    n.factorization 3 ≤ 2 ∧ ∃ x : ℕ, Squarefree x ∧ Nat.Coprime x 6 ∧
      (n+1=x^3 ∨ n+1=x^3*5^4 ∨ n+1=x^3*5^5 ∨ n+1=x^3*7^5) := by
  obtain ⟨hr,h2,h3,hn⟩ := high_data hf hg hi
  have hd := high_deep hr
  have he := blocks (Nat.succ_pos n) hg
  rw [hd,mul_one] at he
  have hs := (deep_residue (n+1)).trans_lt hr
  rw [hd,one_pow,mul_one] at hs
  have hd' : block (n+1) 3 ∣ n+1 := by
    exact dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_pow_self (block (n+1) 3) (by decide : 3≠0)) (block (n+1) 4^4)) (block (n+1) 5^5)) (dvd_of_eq he.symm)
  have c2 := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ block (n+1) 3 from fun u => h2 (u.trans hd'))
  have c3 := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3 ∣ block (n+1) 3 from fun u => h3 (u.trans hd'))
  refine ⟨hn,_,block_squarefree (n+1) 3 (by decide),(c2.mul_left c3).symm,?_⟩
  rcases shape_arithmetic h2 h3 he (block_pos _ _) (block_pos _ _) hs with ⟨u,v|v|v⟩ | ⟨u,v⟩
  · left; simpa only [u,v,one_pow,mul_one] using he
  · right; right; left; simpa only [u,v,one_pow,mul_one] using he
  · right; right; right; simpa only [u,v,one_pow,mul_one] using he
  · right; left; simpa only [u,v,one_pow,mul_one] using he

end
end Mixed366
#print axioms Mixed366.high_deep
#print axioms Mixed366.shape_arithmetic
#print axioms Mixed366.top_shapes
