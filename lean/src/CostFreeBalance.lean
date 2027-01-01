import CostFreeSupport

/-! A grid maximum of the total is a maximum at every place.
For a powerful predecessor, all its primes above 3 contribute
nonpositive local balance. Only two of them can contribute strictly. -/
namespace Global366
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {E : Type} [Field E] [NumberField E] {Z u x y : E} {p : Nat.Primes} {a : ℕ}
  {S : Finset Nat.Primes} {T : Family E}

theorem cost_free_max (hn : Nonrational x y) (hT : BoxFamily S x y T)
    (he : gain S T = boxSum S x y) (hp : p ∈ S) (v : PPlace E p.val) :
    net (T p v) = gridMax (atPlace p v x) (atPlace p v y) := by
  have h₁ (q : Nat.Primes) (hq : q ∈ S) (w : PPlace E q.val) (_ : w ∈ (univ : Finset _)) :
      w.place.weight * net (T q w) ≤ w.place.weight * gridMax (atPlace q w x) (atPlace q w y) := by
    obtain ⟨t,_,ht,hmax⟩ := grid_greatest hn q w
    exact mul_le_mul_of_nonneg_left ((hmax _ (hT q hq w)).trans_eq ht) (Place.weight_pos _).le
  have h₂ (q : Nat.Primes) (hq : q ∈ S) := sum_le_sum (h₁ q hq)
  have hv := (sum_eq_sum_iff_of_le h₂).mp he p hp
  exact mul_left_cancel₀ (Place.weight_pos v.place).ne'
    ((sum_eq_sum_iff_of_le (h₁ p hp)).mp hv v (mem_univ v))

theorem cost_free_core_max (hn : Nonrational x y) (ht : Core a S x y T)
    (hp : p ∈ S) (v : PPlace E p.val) :
    net (T p v) = gridMax (atPlace p v x) (atPlace p v y) :=
  cost_free_max hn ht.1 ht.2.1 hp v

theorem cost_free_balance_zero (ha : 2^60 ≤ a) (hb : Nat.Full 2 (a-1))
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u))
    (ht : Core a (arithSet a) (1-u) (Z-Z^2*u) T)
    (hp : p ∈ arithSet a) (hnot : p ∉ costSet a) :
    localBalance (1-u) (Z-Z^2*u) T p = 0 := by
  obtain ⟨hp5,_,hd,_⟩ := cost_free_removed hp hnot
  rw [localBalance_eq ha hz hu hn hd hp5,neg_eq_zero]
  apply sum_eq_zero
  intro v _
  exact mul_eq_zero_of_right _ ((cost_free_core_max hn ht hp v).trans
    (cost_free_removed_grid ha hb hz hu hn hp hnot v))

theorem cost_free_balance_sum (ha : 2^60 ≤ a) (hb : Nat.Full 2 (a-1))
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u))
    (ht : Core a (arithSet a) (1-u) (Z-Z^2*u) T) :
    (∑ q ∈ arithSet a, localBalance (1-u) (Z-Z^2*u) T q) =
      ∑ q ∈ costSet a, localBalance (1-u) (Z-Z^2*u) T q := by
  symm
  exact sum_subset (filter_subset ..) (fun _ hp hnot =>
    cost_free_balance_zero ha hb hz hu hn ht hp hnot)

theorem cost_free_balance_nonpos (ha : 2^60 ≤ a) (hb : Nat.Full 2 (a-1))
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u))
    (ht : Core a (arithSet a) (1-u) (Z-Z^2*u) T)
    (hp : 5 ≤ p.val) (hd : p.val ∣ a-1) :
    localBalance (1-u) (Z-Z^2*u) T p ≤ 0 := by
  have h1 : 0 < a-1 := by omega
  have hpa := cost_free_coprime (show a-1+1=a by omega) hd
  have hmem : p ∈ arithSet a := by
    apply Finset.mem_subtype.mpr
    simp only [primes,mem_insert,mem_union]
    exact .inr (.inr (.inr (Nat.mem_primeFactors.mpr ⟨p.prop,hd,h1.ne'⟩)))
  rw [localBalance_eq ha hz hu hn hpa hp,neg_nonpos]
  apply sum_nonneg
  intro v _
  rw [cost_free_core_max hn ht hmem v]
  exact mul_nonneg (Place.weight_pos _).le (cost_free_grid (by omega) h1 hp hpa
    (Profile366.gap h1 hb _ p.prop) hz hu v)

theorem cost_free_balance_criterion (ha : 2^60 ≤ a) (hb : Nat.Full 2 (a-1))
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u))
    (ht : Core a (arithSet a) (1-u) (Z-Z^2*u) T) :
    let x := 1-u
    let y := Z-Z^2*u
    boxSum (costSet a) x y ≤ relaxedTarget a x y (arithSet a) ↔
      threshold a x y ≤ ∑ q ∈ costSet a, localBalance x y T q := by
  have h := balance_criterion ha hz hu hn T
  dsimp only at h
  rw [ht.2.1,cost_free_boxSum ha hb hz hu hn,cost_free_balance_sum ha hb hz hu hn ht] at h
  exact h

end
end Global366
#check Global366.cost_free_balance_criterion
#print axioms Global366.cost_free_max
#print axioms Global366.cost_free_core_max
#print axioms Global366.cost_free_balance_zero
#print axioms Global366.cost_free_balance_sum
#print axioms Global366.cost_free_balance_nonpos
#print axioms Global366.cost_free_balance_criterion
