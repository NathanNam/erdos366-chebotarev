import FullMarked
import SieveEnd

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal Factor366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w z Y ω : PadicAlgCl p.val} {d t q g : ℝ} {n : ℕ}

open Weighted93
variable {X : Qbar} {u v : Fin 4 → Qbar}

theorem orders {a : ℕ} (hp : p.val ∣ a) (ha : a=n^3) (hs : Squarefree n)
    (hc : Nat.Coprime n 6) : 3<p.val ∧ a.factorization p.val=3 := by
  subst a
  have hd := p.property.dvd_of_dvd_pow hp
  have hd' := p.property.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hd)
  have hn : n ≠ 0 := by rintro rfl; norm_num at hc
  have low := (p.property.pow_dvd_iff_le_factorization hn).mp
    (show p.val^1 ∣ n by simpa using hd)
  have high : ¬ 2 ≤ n.factorization p.val := by
    intro h
    exact Nat.squarefree_iff_prime_squarefree.mp hs p.val p.property
      (by simpa [pow_two] using (p.property.pow_dvd_iff_le_factorization hn).mpr h)
  have h2 : p.val ≠ 2 := fun h => hd' (by rw [h];decide)
  have h3 : p.val ≠ 3 := fun h => hd' (by rw [h];decide)
  refine ⟨by have := p.property.two_le;omega,?_⟩
  rw [Nat.factorization_pow,Finsupp.smul_apply,show n.factorization p.val=1 by omega]
  norm_num

theorem high (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hi : 2^451 ≤ n+1 ∨ 2^910 ≤ weight (n+1))
    (h : Factored X u) (h' : Factored (-X) v) (hx : X^2=((-(n:ℤ):ℤ):Qbar))
    (σ : Qbar →+* PadicAlgCl p.val) :
    (¬ p.val ∣ n+1 ∧
       ∀ q, 1<q → ∀ s : Bool × Fin 4 → PadicAlgCl p.val,
         (∀ i, s i = σ (pair u v i) ∨ s i = (σ (pair u v i))⁻¹) →
         obtainable p q s = attainable p q s ∧ IsGreatest (obtainable p q s) (cap n p)) ∨
    (p.val ∣ n+1 ∧ 3<p.val ∧ (n+1).factorization p.val=3 ∧
       ∃ b, Profile p (fun i => σ (u i)) b ∧ Profile p (fun i => σ (v i)) (!b)) := by
  by_cases hp : p.val ∣ n+1
  · obtain ⟨_,r,he,hs,hc,_⟩ := Sieve366.high_cube hn hf hg (Sieve366.large hi)
    obtain ⟨ht,ha⟩ := orders hp he hs hc
    exact .inr ⟨hp,ht,ha,both ht ha h h' hx σ⟩
  exact .inl ⟨hp,fun _ hq s hs => ⟨unchanged hn hf hp h h' hx σ hq s hs,
    best hn hf hp h h' hx σ hq s hs⟩⟩

theorem small_primes (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hi : 2^910 ≤ weight (n+1)) (h : Factored X u) (h' : Factored (-X) v)
    (hx : X^2=((-(n:ℤ):ℤ):Qbar)) (hp : p.val=2 ∨ p.val=3)
    (σ : Qbar →+* PadicAlgCl p.val) (hq : 1<q) (s : Bool × Fin 4 → PadicAlgCl p.val)
    (hs : ∀ i, s i = σ (pair u v i) ∨ s i = (σ (pair u v i))⁻¹) :
    IsGreatest (obtainable p q s) (-1) := by
  rcases high hn hf hg (.inr hi) h h' hx σ with ⟨_,ha⟩ | ⟨_,hp',_⟩
  · rw [(ha q hq s hs).1]
    exact high_cost hn hf hg hi h h' hx hp σ q s hs
  omega

end
end Full366
#print axioms Full366.orders
#print axioms Full366.high
#print axioms Full366.small_primes
