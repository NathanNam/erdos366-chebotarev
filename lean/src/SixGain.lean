import SixSupport
import DegreeContactSupport

/-! Only divisors of a and the seven exceptional primes can increase
the score of a fitted family on the arithmetic support. Away from
the exceptions a positive score needs a flag of form 1 or 3. -/
namespace Global366
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {E : Type} [Field E] [NumberField E] {Z u : E}
  {a b : ℕ} {p : Nat.Primes} {t : Test p}

theorem six_good_prime (he : p.val ∉ sevenExceptions) : 5 ≤ p.val := by
  have hp := p.prop.two_le
  have h4 : p.val ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ p.prop)
  simp only [sevenExceptions,mem_insert,mem_singleton,not_or] at he
  omega

theorem six_gain_form (hadj : b+1=a) (hp : p.val ∈ primes a b)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u)) (v : PPlace E p.val)
    (ht : Fits t (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u)))
    (he : p.val ∉ sevenExceptions) (hg : 0 < net t) :
    t.f.form=1 ∨ t.f.form=3 := by
  have hg' : Cprime p < net t := by rwa [Cprime_tail (six_good_prime he)]
  have hs : flagHeight t.f < Bsource/2 :=
    lt_of_not_ge (fun h => hg'.not_ge (zero_ceiling ht (Or.inr h)))
  rcases shortFlag _ hs with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · exact (he (seven_gain hadj hp hz hu hn v ht h hg')).elim

theorem six_gain_nonpos (ha : 2^60 ≤ a) (hadj : b+1=a) (hp : p.val ∈ primes a b)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u)) (v : PPlace E p.val)
    (ht : Fits t (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u)))
    (he : p.val ∉ sevenExceptions) (hd : ¬ p.val ∣ a) : net t ≤ 0 := by
  have hp5 := six_good_prime he
  by_contra! hg
  have hm := six_gain_form hadj hp hz hu hn v ht he hg
  have hs : flagHeight t.f < Bsource/2 := by
    apply lt_of_not_ge
    intro h
    have hi := zero_ceiling ht (.inr h)
    rw [Cprime_tail hp5] at hi
    exact hg.not_ge hi
  obtain ⟨f,hf,hl⟩ := shortList_mem t.f hs
  have hform : f.form = t.f.form := by
    rcases same_sign hl with ⟨hi,hj⟩|⟨hi,hj⟩ <;> simp [Flag.form,hi,hj]
  have hpa : p.val ∉ primes a a := by
    have h' : p.val ∉ a.primeFactors := fun h => hd (Nat.mem_primeFactors.mp h).2.1
    simp only [primes,mem_insert,mem_union,not_or]
    exact ⟨by omega,by omega,h',h'⟩
  have heq : v.val.abv ((f.i:E)*(Z-Z^2*u)-f.j*(1-u))=1 :=
    six_unit ha hz hu hpa v f hf (hform.symm ▸ hm)
  have hZ : IsIntegral ℤ Z := by
    refine ⟨Polynomial.X^2 + Polynomial.X + 1,?_,?_⟩
    · monicity!
    · simpa using hz
  have hU := cover_integral hu
  have hc : contactAt f p v (1-u) (Z-Z^2*u) ≤ 0 := by
    rw [contactAt,heq,Real.log_one,sub_zero]
    have hX := (FinPlace.isIntegral_iff _).mp ((isIntegral_one : IsIntegral ℤ (1:E)).sub hU)
    have hY := (FinPlace.isIntegral_iff _).mp (hZ.sub ((hZ.pow 2).mul hU))
    exact Real.log_nonpos (le_max_of_le_left (v.val.abv.nonneg _)) (max_le (hX _) (hY _))
  have h := local_mixed hn ht f hl
  rw [Cprime_tail hp5,zero_add] at h
  exact hg.not_ge (h.trans (mul_nonpos_of_nonneg_of_nonpos (rate_pos f).le hc))

theorem six_gain_filter (ha : 2^60 ≤ a) (hadj : b+1=a)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u)) {T : Family E}
    (ht : admissible ((primes a b).subtype Nat.Prime) (1-u) (Z-Z^2*u) T) :
    let S := (primes a b).subtype Nat.Prime
    gain S T ≤ gain (S.filter fun q => q.val ∣ a ∨ q.val ∈ sevenExceptions) T := by
  let S : Finset Nat.Primes := (primes a b).subtype Nat.Prime
  let keep := fun q : Nat.Primes => q.val ∣ a ∨ q.val ∈ sevenExceptions
  change (∑ q ∈ S, netAt T q) ≤ ∑ q ∈ S.filter keep, netAt T q
  rw [← sum_filter_add_sum_filter_not S keep (netAt T)]
  apply add_le_of_nonpos_right
  apply sum_nonpos
  intro q hq
  obtain ⟨hqp,hnk⟩ := mem_filter.mp hq
  obtain ⟨hd,he⟩ := not_or.mp hnk
  apply sum_nonpos
  intro v _
  exact mul_nonpos_of_nonneg_of_nonpos (Place.weight_pos _).le
    (six_gain_nonpos ha hadj (Finset.mem_subtype.mp hqp) hz hu hn v (ht q hqp v) he hd)

end
end Global366
#check Global366.six_gain_nonpos
#print axioms Global366.six_gain_form
#print axioms Global366.six_gain_nonpos
#print axioms Global366.six_gain_filter
