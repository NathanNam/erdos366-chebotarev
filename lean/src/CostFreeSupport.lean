import CostFree
import DegreeSides
import BalanceWindow

/-! Exact removal of nonexceptional predecessor primes from the
grid sum. The upper bound holds even for arbitrary fitted tests.
The matching zero value uses the predecessor multiplicity. -/
namespace Global366
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {E : Type} [Field E] [NumberField E] {Z u : E} {p : Nat.Primes} {a b : ℕ}

theorem cost_free_coprime (hadj : b+1=a) (hd : p.val ∣ b) : ¬ p.val ∣ a := by
  rw [← hadj]
  exact fun h => p.prop.not_dvd_one ((Nat.dvd_add_right hd).mp h)

theorem cost_free_predecessor_nonpos (ha : 2^60 ≤ a) (hadj : b+1=a)
    (hp : 5 ≤ p.val) (hd : p.val ∣ b)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u))
    (he : p.val ≠ 11 ∧ p.val ≠ 2989634281) (v : PPlace E p.val)
    {t : Test p} (ht : Fits t (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u))) : net t ≤ 0 := by
  by_contra! hg
  have hg' : Cprime p < net t := by rwa [Cprime_tail hp]
  have hs : flagHeight t.f < Bsource/2 :=
    lt_of_not_ge (fun h => hg'.not_ge (zero_ceiling ht (.inr h)))
  have hm : t.f.form=1 ∨ t.f.form=3 := by
    rcases shortFlag _ hs with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · have hf := (seven_gain_sides hadj hz hu hn v ht h hg').2 hd
      simp only [sevenB,mem_insert,mem_singleton] at hf
      omega
  obtain ⟨f,hf,hl⟩ := shortList_mem t.f hs
  have hform : f.form = t.f.form := by
    rcases same_sign hl with ⟨hi,hj⟩|⟨hi,hj⟩ <;> simp [Flag.form,hi,hj]
  have hpa : p.val ∉ primes a a := by
    have h' : p.val ∉ a.primeFactors :=
      fun h => cost_free_coprime hadj hd (Nat.mem_primeFactors.mp h).2.1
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
  exact hg'.not_ge ((local_mixed hn ht f hl).trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (rate_pos f).le hc)))

theorem cost_free_grid_eq (ha : 2^60 ≤ a) (hadj : b+1=a)
    (hp : 5 ≤ p.val) (hd : p.val ∣ b) (hr : 2 ≤ b.factorization p.val)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u))
    (he : p.val ≠ 11 ∧ p.val ≠ 2989634281) (v : PPlace E p.val) :
    gridMax (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u)) = 0 := by
  obtain ⟨t,ht,heq,_⟩ := grid_greatest hn p v
  exact le_antisymm (heq.symm.trans_le
    (cost_free_predecessor_nonpos ha hadj hp hd hz hu hn he v ht.1))
    (cost_free_grid hadj (by omega) hp (cost_free_coprime hadj hd) (Or.inr hr) hz hu v)

def costSet (a : ℕ) : Finset Nat.Primes :=
  (arithSet a).filter fun p => p.val ∣ a ∨ p.val ∈ ({2,3,11,2989634281} : Finset ℕ)

theorem cost_free_removed (hp : p ∈ arithSet a) (hn : p ∉ costSet a) :
    5 ≤ p.val ∧ p.val ∣ a-1 ∧ ¬ p.val ∣ a ∧ p.val ≠ 11 ∧ p.val ≠ 2989634281 := by
  simp only [costSet,mem_filter,hp,true_and,mem_insert,mem_singleton,not_or] at hn
  have hi : p.val ∈ primes a (a-1) := Finset.mem_subtype.mp hp
  have hp2 := p.prop.two_le
  have hp4 : p.val ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ p.prop)
  refine ⟨by omega,?_,hn.1,hn.2.2.2⟩
  simp only [primes,mem_insert,mem_union] at hi
  rcases hi with h|h|h|h
  · exact (hn.2.1 h).elim
  · exact (hn.2.2.1 h).elim
  · exact (hn.1 (Nat.mem_primeFactors.mp h).2.1).elim
  · exact (Nat.mem_primeFactors.mp h).2.1

theorem cost_free_removed_grid (ha : 2^60 ≤ a) (hb : Nat.Full 2 (a-1))
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u))
    (hp : p ∈ arithSet a) (hnot : p ∉ costSet a) (v : PPlace E p.val) :
    gridMax (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u)) = 0 := by
  obtain ⟨hp5,hd,_,he⟩ := cost_free_removed hp hnot
  have hr : 2 ≤ (a-1).factorization p.val :=
    (p.prop.pow_dvd_iff_le_factorization (by omega : a-1 ≠ 0)).mp
      (hb p.val (Nat.mem_primeFactors.mpr ⟨p.prop,hd,by omega⟩))
  exact cost_free_grid_eq ha (by omega) hp5 hd hr hz hu hn he v

theorem cost_free_boxSum (ha : 2^60 ≤ a) (hb : Nat.Full 2 (a-1))
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u)) :
    boxSum (arithSet a) (1-u) (Z-Z^2*u) = boxSum (costSet a) (1-u) (Z-Z^2*u) := by
  symm
  refine sum_subset (filter_subset ..) ?_
  intro p hp hnot
  exact sum_eq_zero (fun v _ => mul_eq_zero_of_right _
    (cost_free_removed_grid ha hb hz hu hn hp hnot v))

end
end Global366
#check Global366.cost_free_grid_eq
#check Global366.cost_free_boxSum
#print axioms Global366.cost_free_predecessor_nonpos
#print axioms Global366.cost_free_grid_eq
#print axioms Global366.cost_free_boxSum
