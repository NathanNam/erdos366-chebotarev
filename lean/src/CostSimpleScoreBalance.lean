import CostSimpleScore
import CostSimpleChart

/-! On an ordinary predecessor prime the form-one contacts vanish,
    even at primes with exceptional form-seven behavior. The local
    balance at a simple prime then follows from its differential. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

namespace Cost
variable {a : ℕ} {Z u : E} {T : Family E}

theorem simple_one_zero (ha : 2^60 ≤ a) (hp : 5 ≤ p.val) (hpa : ¬p.val ∣ a)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u)) (v : PPlace E p.val)
    (f : Flag) (hf : f ∈ shortList) (h1 : f.form=1) :
    contactAt f p v (1-u) (Z-Z^2*u) = 0 := by
  have hpr : p.val ∉ primes a a := by
    have h : p.val ∉ a.primeFactors := fun h => hpa (Nat.mem_primeFactors.mp h).2.1
    simp only [primes,mem_insert,mem_union,not_or]
    exact ⟨by omega,by omega,h,h⟩
  have heq : v.val.abv ((f.i:E)*(Z-Z^2*u)-f.j*(1-u))=1 :=
    six_unit ha hz hu hpr v f hf (Or.inl h1)
  have hZ : IsIntegral ℤ Z := by
    refine ⟨Polynomial.X^2 + Polynomial.X + 1,?_,?_⟩
    · monicity!
    · simpa using hz
  have hU := cover_integral hu
  refine le_antisymm ?_ (contact_nonneg f hn p v)
  rw [contactAt,heq,Real.log_one,sub_zero]
  have hX := (FinPlace.isIntegral_iff _).mp ((isIntegral_one : IsIntegral ℤ (1:E)).sub hU)
  have hY := (FinPlace.isIntegral_iff _).mp (hZ.sub ((hZ.pow 2).mul hU))
  exact Real.log_nonpos (le_max_of_le_left (v.val.abv.nonneg _)) (max_le (hX _) (hY _))

theorem simple_balance (ha : 2^60 ≤ a) (hp : 5 ≤ p.val) (hpa : ¬p.val ∣ a)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u))
    (ht : ∀ v : PPlace E p.val, net (T p v) =
      gridMax (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u)))
    (hd : ∀ v : PPlace E p.val, ∀ t : Test p,
      Fits t (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u)) →
      VExact p.val ((prism p).D t.s) (-1/2)) :
    localBalance (1-u) (Z-Z^2*u) T p = 4/15 * log p.val := by
  have he (v : PPlace E p.val) : net (T p v) = -(4/15)*log p.val :=
    (ht v).trans (simple_grid_eq hn hp v (hd v) (simple_one_zero ha hp hpa hz hu hn v))
  rw [localBalance_eq ha hz hu hn hpa hp,netAt]
  simp only [he,← sum_mul,sum_weights,one_mul,neg_mul,neg_neg]

theorem simple_balance_root (ha : 2^60 ≤ a) (hp : 5 ≤ p.val) (hpa : ¬p.val ∣ a)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u))
    (ht : ∀ v : PPlace E p.val, net (T p v) =
      gridMax (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u)))
    (hr : ∀ v : PPlace E p.val, VExact p.val (atPlace p v u) 0 ∧
      VExact p.val ((prism p).D (atPlace p v u)) (-1/2)) :
    localBalance (1-u) (Z-Z^2*u) T p = 4/15 * log p.val := by
  apply simple_balance ha hp hpa hz hu hn ht
  intro v t hfit
  have hz' : (atPlace p v Z)^2 + atPlace p v Z + 1 = 0 := by
    simpa using congrArg (atPlace p v) hz
  rw [map_sub,map_one,map_sub,map_mul,map_pow] at hfit
  exact simple_chart (prism p) hp hz' (hr v).1 (hr v).2 hfit

end Cost
end
end Global366
#print axioms Global366.Cost.simple_one_zero
#print axioms Global366.Cost.simple_balance
#print axioms Global366.Cost.simple_balance_root
