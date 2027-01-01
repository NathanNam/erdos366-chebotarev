import MixedRigid

namespace Sieve366
open Mixed366 Weighted93
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 12000

/-- The costs at 2 and 3 each exceed the entire enlarged budget when active. -/
theorem remove {a n : ℕ} (ha : 0<a) (hg : Nat.Full 3 a) (ht : tax a n < 7^35) :
    ¬2 ∣ a ∧ ¬3 ∣ a ∧ n.factorization 3 ≤ 2 := by
  have hu : atTwo a < 230 := by
    by_contra! h
    have hx := (Nat.pow_le_pow_right (by decide : 0<2) h).trans
      (Nat.le_mul_of_pos_right (2^atTwo a) (by positivity : 0 < 3^atThree a n))
    exact ht.not_ge ((by decide : (7:ℕ)^35 ≤ 2^230).trans hx)
  have hv : atThree a n < 90 := by
    by_contra! h
    have hx := (Nat.pow_le_pow_right (by decide : 0<3) h).trans
      (Nat.le_mul_of_pos_left (3^atThree a n) (by positivity : 0 < 2^atTwo a))
    exact ht.not_ge ((by decide : (7:ℕ)^35 ≤ 3^90).trans hx)
  unfold atTwo at hu
  unfold atThree at hv
  refine ⟨?_,?_,by split_ifs at hv <;> omega⟩
  · intro hd
    have h := Paired366.val_ge (p:=⟨2,Nat.prime_two⟩) hg hd ha.ne'
    change 3 ≤ a.factorization 2 at h
    simp [h] at hu
  · intro hd
    have h := Paired366.val_ge (p:=⟨3,Nat.prime_three⟩) hg hd ha.ne'
    change 3 ≤ a.factorization 3 at h
    simp [h] at hv

/-- For odd a, every nontrivial deep factor is already at least 3^6. -/
theorem small_deep {a : ℕ} (h2 : ¬2 ∣ a)
    (hd : block a 4^5 * block a 5^4 * deep a^2 < 7^5) : deep a = 1 := by
  have ub : deep a^2 < 7^5 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.mul_pos
      (pow_pos (block_pos _ _) _) (pow_pos (block_pos _ _) _))) hd
  unfold deep pack
  apply Finset.prod_eq_one
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  have h3 : 3 ≤ p := by
    have hn : p ≠ 2 := fun e => h2 (e ▸ (Nat.mem_primeFactors.mp hp).2.1)
    have := pr.two_le
    omega
  by_cases he : 6 ≤ a.factorization p
  · have dv : p^6 ∣ deep a := by
      rw [pr.pow_dvd_iff_le_factorization (deep_pos a).ne']
      unfold deep
      rw [pack_val _ (by simp)]
      simp [he]
    have lo := (Nat.pow_le_pow_left h3 6).trans (Nat.le_of_dvd (deep_pos a) dv)
    exact False.elim (ub.not_ge ((by decide : (7:ℕ)^5 ≤ (3^6)^2).trans
      (Nat.pow_le_pow_left lo 2)))
  · simp [he]

theorem shapes {x y z a : ℕ} (h2 : ¬2 ∣ a) (h3 : ¬3 ∣ a) (h : a=x^3*y^4*z^5)
    (hy : 0<y) (hz : 0<z) (limit : y^5*z^4 < 7^5) :
    (y=1 ∧ (z=1 ∨ z=5 ∨ z=7 ∨ z=11)) ∨ (y=5 ∧ z=1) := by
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
    exact limit.not_ge ((Nat.pow_le_pow_left h7 5).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hz _)))
  have zb : z < 12 := by
    by_contra! h12
    exact limit.not_ge (((by decide : (7:ℕ)^5 ≤ 12^4).trans (Nat.pow_le_pow_left h12 _)).trans
      (Nat.le_mul_of_pos_left _ (pow_pos hy _)))
  rcases (show y=1 ∨ y=5 by omega) with h1|h5
  · exact Or.inl ⟨h1,by omega⟩
  · refine Or.inr ⟨h5,?_⟩
    by_contra hu
    exact limit.not_ge ((by decide : (7:ℕ)^5 ≤ 5^5*2^4).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left h5.ge _) (Nat.pow_le_pow_left (by omega : 2 ≤ z) _)))

#print axioms remove
#print axioms small_deep
#print axioms shapes
end Sieve366
