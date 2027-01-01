import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos366.RingGate.Projection
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P]

def hit (t u : Y) : ℝ := if t = u then 1 else 0

def misses (f : X → Y) : ℕ := (univ.filter (fun t => ∀ x, f x ≠ t)).card

def count (f : X → Y) (t : Y) : ℝ := ∑ x, hit t (f x)

def pairs (f : X → Y) : ℝ := ∑ x, ∑ y, hit (f x) (f y)

theorem count_sum (f : X → Y) : ∑ t, count f t = (Fintype.card X : ℝ) := by
  unfold count
  rw [sum_comm]
  simp [hit]

theorem count_sq (f : X → Y) : ∑ t, (count f t)^2 = pairs f := by
  have h (u v : Y) : (∑ t, hit t v * hit t u) = hit u v := by
    simp [hit, eq_comm]
  simp only [count,sq,sum_mul,mul_sum]
  rw [sum_comm]
  unfold pairs
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => h (f i) (f j)

theorem cost (f : X → Y) :
    (misses f : ℝ) * (Fintype.card X : ℝ)^2 ≤
      (Fintype.card Y : ℝ)^2 * pairs f - Fintype.card Y * (Fintype.card X : ℝ)^2 := by
  let D : ℝ := Fintype.card Y
  let N : ℝ := Fintype.card X
  let bad := univ.filter (fun t => ∀ x, f x ≠ t)
  have eq : (misses f : ℝ) * N^2 = ∑ t ∈ bad, (D * count f t - N)^2 := by
    have z (t : Y) (ht : t ∈ bad) : count f t = 0 := by
      refine sum_eq_zero fun x _ => ?_
      exact ite_eq_right (Ne.symm ((mem_filter.mp ht).2 x))
    change (bad.card:ℝ) * N^2 = _
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun t ht => by rw [z t ht,mul_zero,zero_sub,neg_sq]
  change (misses f:ℝ) * N^2 ≤ D^2 * pairs f - D * N^2
  rw [eq]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ bad) (fun _ _ _ => sq_nonneg _)).trans ?_
  simp only [sub_sq,mul_pow,sum_add_distrib,sum_sub_distrib,sum_const,
    card_univ,nsmul_eq_mul,← sum_mul,← mul_sum,count_sum,count_sq]
  unfold N D
  exact le_of_eq (by ring)

theorem average (f : P → X → Y)
    (h : ∀ x y, x ≠ y → (Fintype.card Y : ℝ) * (∑ p, hit (f p x) (f p y)) ≤ Fintype.card P) :
    (Fintype.card Y : ℝ) * (∑ p, pairs (f p)) ≤
      Fintype.card P * ((Fintype.card X:ℝ)^2 + Fintype.card X * ((Fintype.card Y:ℝ)-1)) := by
  let D : ℝ := Fintype.card Y
  let S : ℝ := Fintype.card P
  unfold pairs
  rw [sum_comm,mul_sum]
  have bound (x : X) :
      D * (∑ p, ∑ y, hit (f p x) (f p y)) ≤ S * Fintype.card X + S * (D-1) := by
    rw [sum_comm,mul_sum]
    calc
      _ ≤ ∑ y : X, (S + if x = y then S * (D-1) else 0) := by
        refine sum_le_sum fun y _ => ?_
        by_cases e : x = y
        · subst y
          simp only [hit,ite_true,sum_const,card_univ,nsmul_eq_mul,mul_one]
          unfold S
          exact le_of_eq (by ring)
        · rw [ite_eq_right e,add_zero]
          exact h x y e
      _ = _ := by simp [sum_add_distrib,mul_comm]
  refine (sum_le_sum (s := univ) (fun x _ => bound x)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold S D
  exact le_of_eq (by ring)

/-- A universal collision bound gives one seed missing at most D(D-1)/N
targets. No divisibility assumption on the sizes. -/
theorem few_misses [Nonempty P] [Nonempty X] (f : P → X → Y)
    (h : ∀ x y, x ≠ y → (Fintype.card Y : ℝ) * (∑ p, hit (f p x) (f p y)) ≤ Fintype.card P) :
    ∃ p, (misses (f p) : ℝ) * Fintype.card X ≤
      Fintype.card Y * ((Fintype.card Y:ℝ)-1) := by
  by_contra! fail
  have N : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  have D : 0 ≤ (Fintype.card Y:ℝ) := Nat.cast_nonneg _
  have bad (p : P) :
      (Fintype.card Y:ℝ) * ((Fintype.card Y:ℝ)-1) * Fintype.card X <
        (Fintype.card Y : ℝ)^2 * pairs (f p) - Fintype.card Y * (Fintype.card X : ℝ)^2 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right (fail p) N) (by rw [mul_assoc,← sq]; exact cost (f p))
  have strict := sum_lt_sum_of_nonempty univ_nonempty (fun p _ => bad p)
  simp only [sum_const,card_univ,nsmul_eq_mul,sum_sub_distrib,← mul_sum] at strict
  linarith [mul_le_mul_of_nonneg_left (average f h) D]

#print axioms hit
#print axioms misses
#print axioms count
#print axioms pairs
#print axioms count_sum
#print axioms count_sq
#print axioms cost
#print axioms average
#print axioms few_misses
end
end Erdos366.RingGate.Projection
