import CostLedger
import CostSimpleScoreBalance
import CostSimpleJet

/-! Exact cost of the primes occurring once in the predecessor.
No exclusion of primes above 3 in this identity. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

namespace Cost
open Real
variable {Z u x y : E} {a m : ℕ} {T : Family E} {r₁ r₃ : ℝ}

set_option exponentiation.threshold 1000

theorem away (ha : 2^60 ≤ a) (hm : (a-1).factorization p.val=1) :
    ¬ p.val ∣ a := by
  have h1 : 0 < a-1 := by omega
  exact cost_free_coprime (show a-1+1=a by omega)
    ((p.prop.dvd_iff_one_le_factorization h1.ne').mpr hm.ge)

theorem simple_root (ha : 2^60 ≤ a) (hp : 5 ≤ p.val)
    (hm : (a-1).factorization p.val=1)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (v : PPlace E p.val) :
    VExact p.val (atPlace p v u) 0 ∧
    VExact p.val ((prism p).D (atPlace p v u)) (-1/2) := by
  apply cover_simple (prism p) (by omega) hp hm
  simpa [FullPoly,map_ofNat] using congrArg (atPlace p v) hu

theorem single_exact (ha : 2^60 ≤ a) (hp : 5 ≤ p.val)
    (hm : (a-1).factorization p.val=1)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u))
    (ht : ∀ v : PPlace E p.val, net (T p v) =
      gridMax (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u))) :
    localBalance (1-u) (Z-Z^2*u) T p = 4/15 * log p.val :=
  simple_balance_root ha hp (away ha hm) hz hu hn ht (simple_root ha hp hm hu)

theorem single_le (ha : 2^60 ≤ a) (hp : 5 ≤ p.val)
    (hm : (a-1).factorization p.val=1)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u))
    (ht : ∀ v : PPlace E p.val, Fits (T p v) (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u))) :
    netAt T p ≤ -(4/15)*log p.val := by
  have h (v : PPlace E p.val) : net (T p v) ≤ -(4/15)*log p.val := by
    apply simple_net_le hn hp v (ht v) _ (simple_one_zero ha hp (away ha hm) hz hu hn v)
    have hz' : (atPlace p v Z)^2 + atPlace p v Z + 1=0 := by simpa using congrArg (atPlace p v) hz
    have hf := ht v
    rw [map_sub,map_one,map_sub,map_mul,map_pow] at hf
    obtain ⟨h1,h2⟩ := simple_root ha hp hm hu v
    exact simple_chart (prism p) hp hz' h1 h2 hf
  have hh := sum_le_sum (s:=univ) fun v _ =>
    mul_le_mul_of_nonneg_left (h v) (Place.weight_pos v.place).le
  rwa [← sum_mul,sum_weights,one_mul] at hh

def regular (a : ℕ) : Prop :=
  ∀ p : Nat.Primes, 5 ≤ p.val → a.factorization p.val = 0 ∨ 3 ≤ a.factorization p.val

theorem regular_full (ha : 0<a) (h : Nat.Full 3 a) : regular a :=
  fun p _ => Profile366.gap ha h p.val p.prop

theorem ordinary_max (ha : 2^60 ≤ a) (hM : a < 2^456) (hreg : regular a)
    (hp : 5 ≤ p.val) (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u))
    (ht : ∀ v : PPlace E p.val, net (T p v) =
      gridMax (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u))) :
    localBalance (1-u) (Z-Z^2*u) T p ≤ debit a p + 4/15 * log (single a p) := by
  rw [single]
  by_cases hb : (a-1).factorization p.val=1
  · rw [ite_eq_left ⟨hp,hb⟩,single_exact ha hp hb hz hu hn ht,debit,
      Nat.factorization_eq_zero_of_not_dvd (away ha hb),Nat.cast_zero,mul_zero,zero_mul,zero_add]
  rw [ite_eq_right (by simp [hb]),Nat.cast_one,log_one,mul_zero,add_zero]
  rcases hreg p hp with hm|hm
  · have h0 : 0<a := by omega
    have hd : ¬ p.val ∣ a := by
      intro hd
      have := (p.prop.dvd_iff_one_le_factorization h0.ne').mp hd
      omega
    rw [localBalance_eq ha hz hu hn hd hp,debit,hm,Nat.cast_zero,mul_zero,zero_mul,neg_nonpos]
    apply sum_nonneg
    intro v _
    rw [ht v]
    exact mul_nonneg (Place.weight_pos _).le
      (cost_free_grid (b:=a-1) (by omega) (by omega) hp hd (by omega) hz hu v)
  exact balance_upper ha hp hm (cap_exponent (by omega) hM p) hz hu hn ht

theorem all_max (ha : 2^60 ≤ a) (hM : a < 2^456) (hreg : regular a)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u))
    (ht : BoxFamily (arithSet a) (1-u) (Z-Z^2*u) T)
    (hg : gain (arithSet a) T = boxSum (arithSet a) (1-u) (Z-Z^2*u)) :
    let x := 1-u
    let y := Z-Z^2*u
    (∑ p ∈ arithSet a, localBalance x y T p) ≤
      top*log a + smallPart a x y T + (4/15)*log (singleProduct a) :=
  ledger (by omega) (fun _ h hp => ordinary_max ha hM hreg hp hz hu hn (cost_free_max hn ht hg h))

end Cost
end
end Global366

#print axioms Global366.Cost.single_exact
#print axioms Global366.Cost.single_le
#print axioms Global366.Cost.ordinary_max
#print axioms Global366.Cost.all_max
