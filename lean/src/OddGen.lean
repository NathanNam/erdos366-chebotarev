import FullWindow

namespace Odd366

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- The rectangular grid has more points than residue classes. A collision
gives a nontrivial vector whose two coordinate squares are ≤ m and < m respectively. -/
private theorem small_gen {u m : ℤ} (hm : 1<m) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a^2≤m ∧ b^2<m ∧ m ∣ a+u*b := by
  let r := m.toNat.sqrt
  have hpos : 0<m := by omega
  let s := (m.toNat-1).sqrt
  have hr : (r:ℤ)^2 ≤ m := by
    have h : (r:ℤ)*r ≤ (m.toNat:ℤ) := by exact_mod_cast Nat.sqrt_le m.toNat
    rwa [pow_two,← Int.toNat_of_nonneg hpos.le]
  have hs : (s:ℤ)^2 < m := by
    have h : (s:ℤ)*s ≤ ((m.toNat-1:ℕ):ℤ) := by exact_mod_cast Nat.sqrt_le (m.toNat-1)
    rw [pow_two]
    omega
  have hcard : m.toNat < (r+1)*(s+1) := by
    rcases le_or_gt r s with h|h
    · exact (Nat.lt_succ_sqrt m.toNat).trans_le (Nat.mul_le_mul_left _ (by omega))
    have hlow := Nat.lt_succ_sqrt (m.toNat-1)
    change m.toNat-1 < (s+1)*(s+1) at hlow
    have ht : m.toNat ≤ (s+1)*(s+1) := by omega
    exact ht.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  let g (x : Fin (r+1) × Fin (s+1)) : ℤ := (x.1.val:ℤ) + u*x.2.val
  let f (x : Fin (r+1) × Fin (s+1)) : Fin m.toNat :=
    ⟨(g x % m).toNat, (Int.toNat_lt_toNat hpos).mpr (Int.emod_lt_of_pos _ hpos)⟩
  obtain ⟨x,y,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [Fintype.card_prod,Fintype.card_fin] using hcard)
  have hdiff (q : ℕ) (i j : Fin (q+1)) : ((i.val:ℤ)-j.val)^2≤(q:ℤ)^2 := by
    have h₁ : 0 ≤ (q:ℤ)-((i.val:ℤ)-j.val) := by omega
    have h₂ : 0 ≤ (q:ℤ)+((i.val:ℤ)-j.val) := by omega
    nlinarith only [mul_nonneg h₁ h₂]
  refine ⟨(x.1.val:ℤ)-y.1.val, (x.2.val:ℤ)-y.2.val, ?_,(hdiff r _ _).trans hr,(hdiff s _ _).trans_lt hs,?_⟩
  · by_contra! h
    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · have hmod : g y ≡ g x [ZMOD m] := by
      have hval : ((g y % m).toNat:ℤ) = ((g x % m).toNat:ℤ) :=
        congrArg (fun t : Fin m.toNat => (t.val:ℤ)) heq.symm
      rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne'),
        Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')] at hval
    rw [show (x.1.val:ℤ)-y.1.val + u*((x.2.val:ℤ)-y.2.val) = g x - g y by unfold g; ring]
    exact Int.modEq_iff_dvd.mp hmod

private theorem dichotomy (t : ℤ) : ∃ i, t=2*i ∨ t=2*i+1 :=
  ⟨t/2,by omega⟩

private theorem no_even_norm {m a b : ℤ} (hm : ¬ 2 ∣ m)
    (hn : a^2-a*b+b^2=2*m) : False := by
  obtain ⟨i,rfl|rfl⟩ := dichotomy a
  all_goals obtain ⟨j,rfl|rfl⟩ := dichotomy b
  all_goals ring_nf at hn
  all_goals omega

/-- An elementary Eisenstein norm representation adapted to the
specific congruence. The small positive norm is a multiple of m below
3m. The even possibility would force both coordinates even. -/
theorem norm_gen {u m : ℤ} (_hu : 1<u) (hm : 1<m) (hodd : ¬ (2:ℤ) ∣ m)
    (hd : m ∣ u^2+u+1) :
    ∃ a b : ℤ, a^2-a*b+b^2=m ∧ m ∣ a+u*b := by
  obtain ⟨a,b,hne,ha,hb,hd'⟩ := small_gen (u:=u) hm
  refine ⟨a,b,?_,hd'⟩
  have hlo : 0 < a^2-a*b+b^2 := by
    rcases hne with h|h
    · nlinarith only [sq_pos_of_ne_zero h,sq_nonneg b,sq_nonneg (a-b)]
    · nlinarith only [sq_pos_of_ne_zero h,sq_nonneg a,sq_nonneg (a-b)]
  have hhi : a^2-a*b+b^2 < 3*m := by
    nlinarith only [ha,hb,sq_nonneg (a+b)]
  have hdiv : m ∣ a^2-a*b+b^2 := by
    rw [show a^2-a*b+b^2 = (a+u*b)*(a-(u+1)*b) + (u^2+u+1)*b^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left hd' _)
      (dvd_mul_of_dvd_left hd _)
  obtain ⟨k,hk⟩ := hdiv
  have hp : 0 < m := by omega
  have kl : 0 < k := pos_of_mul_pos_right (hk ▸ hlo) hp.le
  have kh : k < 3 := lt_of_mul_lt_mul_left (by rw [← hk,mul_comm m 3]; exact hhi) hp.le
  rcases (show k=1 ∨ k=2 by omega) with h|h
  · rwa [h,mul_one] at hk
  · exact (no_even_norm hodd (show a^2-a*b+b^2 = 2*m by rw [hk,h,mul_comm m 2])).elim

end Odd366

#print axioms Odd366.norm_gen
