import FullThree
import FullBinary
import FullAway
import FullFlip

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal Factor366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w z Y ω : PadicAlgCl p.val} {d t q g : ℝ} {n : ℕ}

theorem point (hn : 0<n) (hf : Nat.Full 2 n) (ha : ¬p.val ∣ n+1)
    (hsq : Y^2=-(n:PadicAlgCl p.val)) (eq : w^4-8*Y*w^3+18*w^2-27=0)
    (hw : VExact p.val w t) (hq : 1<q) (hr : Ready hex p q w g) :
    g ≤ limit n p t ∧ (‖w‖=1 ∨ p.val=3) := by
  unfold limit
  by_cases h2 : p.val=2
  · rw [ite_eq_left h2]
    rw [h2] at ha
    have h4 : 4 ∣ n := hf 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega,hn.ne'⟩)
    obtain ⟨hu,hg⟩ := binary h2 hn h4 hsq eq hq hr
    exact ⟨hg,.inl (by simpa [VExact] using hu)⟩
  rw [ite_eq_right h2]
  by_cases h3 : p.val=3
  · rw [ite_eq_left h3]
    exact ⟨ternary h3 hn hf (by rwa [h3] at ha) hsq eq hw hq hr,.inr h3⟩
  rw [ite_eq_right h3]
  have hp : 3 < p.val := by have := p.property.two_le; omega
  have x := ordinary hp hn hf ha hsq eq
  exact ⟨tame_cap hp hq x hr,.inl (by simpa [VExact] using x.1)⟩

variable {X : Qbar} {u v : Fin 4 → Qbar}

def obtainable (p : Nat.Primes) (q : ℝ) (s : Bool × Fin 4 → PadicAlgCl p.val) : Set ℝ :=
  {g | ∃ d : Bool × Fin 4 → ℝ, (∀ i, Ready hex p q (s i) (d i)) ∧ 8*g = ∑ i, d i}

theorem lift_scores {s : Bool × Fin 4 → PadicAlgCl p.val} :
    attainable p q s ⊆ obtainable p q s := by
  rintro _ ⟨d,hd,he⟩
  exact ⟨d,fun i => Sieve366.of_local (hd i),he⟩

theorem best (hn : 0<n) (hf : Nat.Full 2 n)
    (ha : ¬p.val ∣ n+1) (h : Factored X u) (h' : Factored (-X) v)
    (hx : X^2=((-(n:ℤ):ℤ):Qbar)) (σ : Qbar →+* PadicAlgCl p.val)
    (hq : 1<q) (s : Bool × Fin 4 → PadicAlgCl p.val)
    (hs : ∀ i, s i = σ (pair u v i) ∨ s i = (σ (pair u v i))⁻¹) :
    IsGreatest (obtainable p q s) (cap n p) := by
  refine ⟨lift_scores (Factor366.exact_away hn hf ha h h' hx σ q s hs).1,?_⟩
  rintro c ⟨d,hd,he⟩
  obtain ⟨d₀,hd₀,_⟩ := reaches hn hf ha h h' hx σ
  have bound : ∑ i,d i ≤ 8*cap n p := by
    rw [← sum_limit h h' σ]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨Y,hy,e⟩ := pair_root h h' hx σ i
    have hy' : Y^2=-(n:PadicAlgCl p.val) := by simpa using hy
    have z := vExact_padVal ((map_ne_zero_iff σ σ.injective).mpr (pair_nz h h' i))
    have hinv := (point hn hf ha hy' e z (by norm_num : (1:ℝ)<3.87)
      (Sieve366.of_local (hd₀ i))).2
    have hr := hd i
    have hr' : Ready hex p q (σ (pair u v i)) (d i) := by
      rcases hs i with h1|h1
      · rwa [h1] at hr
      · rw [h1] at hr
        exact Full366.reverse hr hinv
    exact (point hn hf ha hy' e z hq hr').1
  linarith only [he,bound]

end
end Full366
#print axioms Full366.point
#print axioms Full366.lift_scores
#print axioms Full366.best
