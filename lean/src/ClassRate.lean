import CubeScores
import MixedRigid

namespace Class366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Mixed366 Real

def rate (a : ℕ) (p : Nat.Primes) : ℝ :=
  OcticScore.rate a p + extra (a.factorization p.val) +
    unitCost * atTwo a * (if p.val=2 then 1 else 0) +
    (1/4)*(if p.val=3 then 1 else 0)

theorem bill (a : ℕ) : HasPrimeSum (rate a)
    (0.10006125 * log a - log 2 - log 3 +
    unitCost * (log (mass a) - 20 * log a) +
    unitCost * atTwo a * log 2 + (1/4) * log 3) :=
  (((OcticScore.price a).add (extra_price a)).add
    (HasPrimeSum.two.const_mul _)).add (HasPrimeSum.three.const_mul _)

def Good3 (n : ℕ) : Prop := n%9=4 ∨ 27 ∣ n

theorem rates {n : ℕ} (hn : 0<n) (h3 : Good3 n)
    (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    {X : Qbar} {w v : Fin 4 → Qbar} (h : Factored X w) (h' : Factored (-X) v)
    (hx : X^2=((-(n:ℤ):ℤ):Qbar)) :
    Scores w v 3.87 (rate (n+1)) := by
  have ea : (-(n:ℤ)-1).natAbs=n+1 := by omega
  have eb : (-(n:ℤ)).natAbs=n := by simp
  have hz : ¬3 ∣ n+1 := by unfold Good3 at h3; omega
  intro p σ
  by_cases hp : p.val=3
  · have hm := Nat.factorization_eq_zero_of_not_dvd hz
    have hr : rate (n+1) p=CubeTail366.localRate (n+1) p := by
      simp [rate,CubeTail366.localRate,hp,hm,extra,units]
    rw [hr]
    rcases h3 with q|q
    · exact CubeTail366.special_scores q h h' (by simpa using hx) hf hg p σ
    have hv : 3 ≤ n.factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mp q
    have t := OcticScore.scores3 h h' hx (by omega) (by omega)
      (eb.symm ▸ hf) (ea.symm ▸ hg) p σ
    rw [ea,eb] at t
    simpa only [OcticScore.refinedRate,OcticScore.refund3,hm,
      ite_eq_right (by decide : ¬3≤(0:ℕ)),ite_eq_left hv,CubeTail366.localRate] using t
  have t := Mixed366.scores h h' hx (by omega) (by omega)
    (eb.symm ▸ hf) (ea.symm ▸ hg) p σ
  rw [ea,eb] at t
  simpa only [rate,tariff,ite_eq_right hp,mul_zero,add_zero] using t

end
end Class366
#print axioms Class366.bill
#print axioms Class366.rates
