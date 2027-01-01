import MixedRigid

namespace CubeTail366
open Weighted93
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 12000

variable {a n x d : ℕ}

/-- The exponents in the weight above a cube can only come from the coefficient. -/
theorem cube_weight_dvd (ha : 0 < a) (h : a=x^3*d) :
    weight a ∣ a^2*d^3 := by
  have hx : 0 < x := by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at h
    omega
  have hd : 0 < d := Nat.pos_of_mul_pos_left (h ▸ ha : 0 < x^3*d)
  apply (Nat.factorization_le_iff_dvd (Mixed366.weight_pos _).ne'
    (show 0 < a^2*d^3 by positivity).ne').mp
  intro p
  change (Mixed366.pack wt a).factorization p ≤ _
  rw [Mixed366.pack_val _ (by decide), Nat.factorization_mul (by positivity) (by positivity),
    Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  have hval : a.factorization p = 3*x.factorization p + d.factorization p := by
    rw [h, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  unfold wt
  rw [hval]
  omega

theorem large_scaled_cube (h : n+1=x^3*d) (hd : d ≤ 7^5)
    (hi : 2^910 ≤ weight (n+1)) : 2^432 ≤ n+1 := by
  have dp : 0 < d := Nat.pos_of_mul_pos_left
    (show 0 < x^3*d from h ▸ (show 0 < n+1 by omega))
  have hle := Nat.le_of_dvd (show 0 < (n+1)^2*d^3 by positivity)
    (cube_weight_dvd (Nat.succ_pos n) h)
  by_contra! hl
  have hcap := Nat.mul_le_mul (Nat.pow_le_pow_left hl.le 2) (Nat.pow_le_pow_left hd 3)
  exact (by decide : ¬ (2:ℕ)^910 ≤ (2^432)^2*(7^5)^3) (hi.trans (hle.trans hcap))

theorem cube_mod_nine (hc : x.Coprime 6) :
    x^3 % 9 = 1 ∨ x^3 % 9 = 8 := by
  have h3 : ¬ 3 ∣ x := Nat.prime_three.coprime_iff_not_dvd.mp
    (hc.symm.of_dvd_left (by decide : 3 ∣ 6))
  rw [Nat.pow_mod]
  have h : x%9=1 ∨ x%9=2 ∨ x%9=4 ∨ x%9=5 ∨ x%9=7 ∨ x%9=8 := by omega
  rcases h with e|e|e|e|e|e <;> rw [e] <;> decide

/-- On the powerful side any factor 3 forces a factor 9. -/
theorem three_powerful (hn : 0 < n) (hf : Nat.Full 2 n) :
    3 ∣ n → 9 ∣ n := fun h => hf 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h,hn.ne'⟩)

theorem discard_four (hn : 0 < n) (hf : Nat.Full 2 n) (hi : 2^910 ≤ weight (n+1))
    (h4 : n%9=4 → n+1 < 2^432) (hc : x.Coprime 6)
    (h : n+1=x^3*d) (hd : d ≤ 7^5) (hm : d%9=4) : False := by
  have hres : (n+1)%9=4 ∨ (n+1)%9=5 := by
    rw [h,Nat.mul_mod,hm]
    rcases cube_mod_nine hc with u|u <;> rw [u] <;> decide
  have h9 := three_powerful hn hf
  exact (large_scaled_cube h hd hi).not_gt (h4 (by omega))

theorem top_residue (hn : 0 < n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hi : 2^910 ≤ weight (n+1)) (h4 : n%9=4 → n+1 < 2^432) :
    ∃ x : ℕ, Squarefree x ∧ Nat.Coprime x 6 ∧
      ((n+1=x^3 ∧ (n%9=0 ∨ n%9=7)) ∨ (n+1=5^5*x^3 ∧ n%9=1)) := by
  obtain ⟨_,x,hs,hc,he⟩ := Mixed366.top_shapes hf hg hi
  refine ⟨x,hs,hc,?_⟩
  rcases he with e|e|e|e
  · left
    refine ⟨e,?_⟩
    have hres : (n+1)%9=1 ∨ (n+1)%9=8 := by rw [e]; exact cube_mod_nine hc
    omega
  · exact (discard_four hn hf hi h4 hc e (by decide) (by decide)).elim
  · right
    refine ⟨e.trans (Nat.mul_comm _ _),?_⟩
    have hres : (n+1)%9=2 ∨ (n+1)%9=7 := by
      rw [e,Nat.mul_mod]
      rcases cube_mod_nine hc with u|u <;> rw [u] <;> decide
    have h9 := three_powerful hn hf
    omega
  · exact (discard_four hn hf hi h4 hc e (by decide) (by decide)).elim

end CubeTail366
#print axioms CubeTail366.cube_weight_dvd
#print axioms CubeTail366.large_scaled_cube
#print axioms CubeTail366.cube_mod_nine
#print axioms CubeTail366.three_powerful
#print axioms CubeTail366.discard_four
#print axioms CubeTail366.top_residue
