import FullRate

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal Factor366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w z Y ω : PadicAlgCl p.val} {d t q g : ℝ} {n : ℕ}

variable {X : Qbar} {u v : Fin 4 → Qbar}

theorem paid (hp : 3<p.val) (h : Factored X u) (σ : Qbar →+* PadicAlgCl p.val)
    (b : Bool) (hc : JExact (8*(σ X+ε b)) 3 2) :
    ∃ f : Fin 4 → ℝ, (∀ i, hex.Local p 3.8652 (σ (u i)) (f i)) ∧ ∑ i, f i = prize b :=
  Ordinary366.benchmark hp b (le_refl (3:ℝ))
    (by rw [show (3:ℝ)-1=2 by norm_num]; exact hc) (fun i => σ (u i))
    (h.eq_flag σ b) (h.exact_flag σ b hc.val)
    le_rfl (by norm_num) (by norm_num) (by norm_num) (floor_score b)

theorem earn (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hi : 2^451 ≤ n+1) (h : Factored X u) (h' : Factored (-X) v)
    (hx : X^2=((-(n:ℤ):ℤ):Qbar)) : Scores u v 3.8652 (pay (n+1)) := by
  intro p σ
  by_cases hp : p.val ∣ n+1
  · obtain ⟨_,r,he,hs,hc,_⟩ := Sieve366.high_cube hn hf hg (Sieve366.large (.inl hi))
    obtain ⟨ht,ha⟩ := orders hp he hs hc
    have hh : (σ X)^2=(-(n:ℤ):ℤ) := by rw [← map_pow,hx]; simp
    have hr := OcticInput.prod hh (by omega)
    rw [show (-(n:ℤ)-1).natAbs=n+1 by omega,ha,Nat.cast_ofNat] at hr
    obtain ⟨b,hb⟩ := OcticInput.select (by norm_num : (3:ℝ)≤3) hr
    norm_num [OcticInput.shift,show p.val≠2 by omega] at hb
    obtain ⟨d,hd,sd⟩ := paid ht h σ b hb
    obtain ⟨t,hd',st⟩ := paid ht h' σ (!b) (by rw [map_neg,negflag]; exact hb.neg)
    refine ⟨fun i => if i.1 then d i.2 else t i.2,?_,?_⟩
    · rintro ⟨a,i⟩
      cases a
      · exact hd' i
      · exact hd i
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [Bool.false_eq_true,ite_false,ite_true,sd,st]
    cases b <;> norm_num [pay,prize,ha,show p.val≠2 by omega,show p.val≠3 by omega]
  · obtain ⟨f,hf',he⟩ := (exact_away hn hf hp h h' hx σ 3.8652
      (fun i => σ (pair u v i)) (fun _ => Or.inl rfl)).1
    refine ⟨f,hf',?_⟩
    rw [← he]
    have : pay (n+1) p ≤ cap n p := by
      simp only [pay,Nat.factorization_eq_zero_of_not_dvd hp,cap,Nat.cast_zero]
      split_ifs <;> norm_num
    exact mul_le_mul_of_nonneg_left this (by norm_num)

end
end Full366
#print axioms Full366.paid
#print axioms Full366.earn
