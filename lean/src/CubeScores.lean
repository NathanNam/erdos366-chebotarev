import CubeTernary
import CubeResidue

namespace CubeTail366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Mixed366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option exponentiation.threshold 600

open OcticScore
variable {p : Nat.Primes} {X : Qbar} {w v : Fin 4 → Qbar}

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


def localRate (a : ℕ) (p : Nat.Primes) : ℝ :=
  OcticScore.rate a p + (1/4)*(if p.val=3 then 1 else 0)

theorem bill (a : ℕ) : HasPrimeSum (localRate a)
    (0.10006125*log a-log 2-log 3+(1/4)*log 3) :=
  (OcticScore.price a).add (HasPrimeSum.three.const_mul _)

theorem special_scores {b : ℕ} (hb : b%9=4) (h : Factored X w) (h' : Factored (-X) v)
    (hx : X^2= -(b:Qbar)) (hf : Nat.Full 2 b) (hg : Nat.Full 3 (b+1)) :
    Scores w v 3.87 (localRate (b+1)) := by
  have he := hx
  intro p σ
  unfold localRate
  by_cases hp : p.val = 3
  · have hz : ¬ p.val ∣ (b+1) := by rw [hp]; omega
    apply CubeTail366.combine (four_score h hp hb he σ) (four_score h' hp hb (by rw [neg_sq,he]) σ)
    rw [ite_eq_left hp,OcticScore.rate,Nat.factorization_eq_zero_of_not_dvd hz,
      ite_eq_left hp,ite_eq_right (by omega : p.val≠2)]
    norm_num
  rw [ite_eq_right hp,mul_zero,add_zero]
  have ea : (-(b:ℤ)-1).natAbs=b+1 := by omega
  have eb : (-(b:ℤ)).natAbs=b := by simp
  have hx' : X^2=((-(b:ℤ):ℤ):Qbar) := by rw [Int.cast_neg,Int.cast_natCast,he]
  rw [← ea]
  exact OcticScore.allScores (B:=-(b:ℤ)) h h' hx' (by omega) (by omega) (eb.symm ▸ hf) (ea.symm ▸ hg) p σ

end
end CubeTail366
#print axioms CubeTail366.bill
#print axioms CubeTail366.special_scores
