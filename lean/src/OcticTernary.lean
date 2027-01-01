import OcticTernaryMarked

/- Combine the two signs and insert the improved prime-three term. -/
namespace OcticScore
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {p : Nat.Primes} {B : ℤ} {X : Qbar} {w v : Fin 4 → Qbar}

def refund3 (a b : ℕ) : ℝ :=
  let m := a.factorization 3
  if 3 ≤ m then (branchBonus true m + branchBonus false m)/8
  else if 3 ≤ b.factorization 3 then 1/4 else 0

def extra3 (B : ℤ) := refund3 (B-1).natAbs B.natAbs

private lemma combine {a b c : ℝ} {σ : Qbar →+* PadicAlgCl p.val}
    (one : Gains σ w a) (two : Gains σ v b) (le : c ≤ a+b) :
    ∃ d : Bool × Fin 4 → ℝ, (∀ i, hex.Local p 3.87 (σ (pair w v i)) (d i)) ∧
      c ≤ ∑ i,d i := by
  obtain ⟨d,hd,sd⟩ := one
  obtain ⟨t,ht,st⟩ := two
  refine ⟨fun i => if i.1 then d i.2 else t i.2,?_,?_⟩
  · rintro ⟨u,i⟩
    cases u
    · exact ht i
    · exact hd i
  · rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [Bool.false_eq_true,ite_false,ite_true]
    linarith only [sd,st,le]

theorem at_three (h : Factored X w) (h' : Factored (-X) v)
    (hx : X^2=(B:Qbar)) (hb : B ≠ 0) (ha : B-1 ≠ 0)
    (hf : Nat.Full 2 B.natAbs) (hg : Nat.Full 3 (B-1).natAbs)
    (hp : p.val=3) (σ : Qbar →+* PadicAlgCl p.val) :
    ∃ d : Bool × Fin 4 → ℝ, (∀ i, hex.Local p 3.87 (σ (pair w v i)) (d i)) ∧
      8*(rate (B-1).natAbs p + extra3 B) ≤ ∑ i,d i := by
  have h2 : p.val ≠ 2 := by omega
  have e3 : (B-1).natAbs.factorization 3 = (B-1).natAbs.factorization p.val := by rw [hp]
  have f3 : B.natAbs.factorization 3 = B.natAbs.factorization p.val := by rw [hp]
  by_cases e : 3 ≤ (B-1).natAbs.factorization p.val
  · have m : 3 ≤ ((B-1).natAbs.factorization p.val:ℝ) := by exact_mod_cast e
    obtain ⟨b,hc⟩ := OcticInput.select m (OcticInput.prod (map_sq σ hx) ha)
    simp only [shift,ite_eq_right h2,mul_zero,add_zero] at hc
    have a := marked_extra h hp σ b _ e hc
    have t := marked_extra h' hp σ (!b) _ e (by rw [map_neg,negflag]; exact hc.neg)
    apply combine a t
    unfold extra3 refund3 rate
    dsimp only
    rw [ite_eq_right h2,ite_eq_left hp,e3,ite_eq_left e]
    cases b <;> simp only [unitRate,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ite_true,ite_false] <;> linarith
  have ne : ¬p.val ∣ (B-1).natAbs := by
    intro d
    have hn := Int.natAbs_ne_zero.mpr ha
    exact e ((p.property.pow_dvd_iff_le_factorization hn).mp
      (hg _ (Nat.mem_primeFactors.mpr ⟨p.property,d,hn⟩)))
  have ze := Nat.factorization_eq_zero_of_not_dvd ne
  unfold extra3 refund3
  dsimp only
  rw [e3,f3,ite_eq_right e]
  by_cases f : 3 ≤ B.natAbs.factorization p.val
  · apply combine (deep_root h hx hb hp σ f) (deep_root h' (by rw [neg_sq,hx]) hb hp σ f)
    rw [ite_eq_left f,rate,ze,ite_eq_right h2,ite_eq_left hp]
    norm_num
  rw [ite_eq_right f,add_zero]
  exact allScores h h' hx hb ha hf hg p σ

def refinedRate (a b : ℕ) (p : Nat.Primes) : ℝ :=
  rate a p + refund3 a b * (if p.val=3 then 1 else 0)

theorem price3 (a b : ℕ) : HasPrimeSum (refinedRate a b)
    (0.10006125*log a - log 2 - log 3 + refund3 a b * log 3) :=
  (price a).add (HasPrimeSum.three.const_mul _)

theorem scores3 (h : Factored X w) (h' : Factored (-X) v)
    (hx : X^2=(B:Qbar)) (hb : B ≠ 0) (ha : B-1 ≠ 0)
    (hf : Nat.Full 2 B.natAbs) (hg : Nat.Full 3 (B-1).natAbs) :
    Scores w v 3.87 (refinedRate (B-1).natAbs B.natAbs) := by
  intro p σ
  unfold refinedRate
  by_cases hp : p.val = 3
  · rw [ite_eq_left hp,mul_one]
    exact at_three h h' hx hb ha hf hg hp σ
  rw [ite_eq_right hp,mul_zero,add_zero]
  exact allScores h h' hx hb ha hf hg p σ

end
end OcticScore
#print axioms OcticScore.at_three
#print axioms OcticScore.price3
#print axioms OcticScore.scores3

