import SieveHeight
import SieveRoots
import SieveWitness
import SieveCoeff
import MixedGains

namespace Sieve366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Mixed366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {g q : ℝ} {s : Shape} {x : PadicAlgCl p.val}
variable {X : Qbar} {w v : Fin 4 → Qbar}

theorem of_local (h : s.Local p q x g) : Ready s p q x g :=
  fun hq u z hu hz h0 h1 h2 => localBridge s p q hq u z x g hu hz h0 h1 h2 h

def gain (b : Bool) : ℝ := if b then 3.128 else 1.53995

theorem numeric (b : Bool) : gain b ≤ score 3.87 (hex.weightLog b) 5 5 := by
  cases b <;> simp [gain,score,weightLog] <;> beal_num

theorem promo (hp : p.val=5) (b : Bool) (h : JBound (x-ε b) 5 5) :
    Ready hex p 3.87 x (gain b) := by
  intro hq u z hu he _ h1 h2
  subst x
  change hex.Witness hq u z (gain b)
  exact mark hp hq hu (by cases b <;> assumption) h (numeric b)

theorem quartic (h : Factored X w) (hp : p.val=5)
    (σ : Qbar →+* PadicAlgCl p.val) (b : Bool) (hc : JExact (8*(σ X+ε b)) 5 5) :
    ∃ d : Fin 4 → ℝ, (∀ i, Ready hex p 3.87 (σ (w i)) (d i)) ∧ gain b ≤ ∑ i,d i := by
  obtain ⟨j,hj,ho⟩ := special hp b hc (fun i => σ (w i)) (h.eq_flag σ b)
    (h.exact_flag σ b hc.val)
  refine ⟨fun i => if i=j then gain b else 0,?_,by simp⟩
  intro i
  dsimp only
  split
  · subst i
    exact promo hp b hj
  · exact of_local (ho i (by assumption))

def enhanced (a n : ℕ) (p : Nat.Primes) : ℝ :=
  tariff a n p + (if p.val=5 then unitCost*35 else 0)

theorem scores {n : ℕ} (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (h5 : (n+1).factorization 5=5) (h : Factored X w) (h' : Factored (-X) v)
    (hx : X^2=((-(n:ℤ):ℤ):Qbar)) :
    ReadyScores w v 3.87 (enhanced (n+1) n) := by
  intro p σ
  by_cases hp : p.val=5
  · have hh : (σ X)^2=-(n:PadicAlgCl p.val) := by rw [← map_pow,hx]; simp
    obtain ⟨b,hc⟩ := coefficient hp h5 hh
    obtain ⟨d,hd,sd⟩ := quartic h hp σ b hc
    obtain ⟨t,ht,st⟩ := quartic h' hp σ (!b) (by rw [map_neg,negflag]; exact hc.neg)
    refine ⟨fun i => if i.1 then d i.2 else t i.2,?_,?_⟩
    · rintro ⟨u,i⟩
      cases u
      · exact ht i
      · exact hd i
    · rw [Fintype.sum_prod_type,Fintype.sum_bool]
      simp only [Bool.false_eq_true,ite_false,ite_true]
      apply le_trans _ (add_le_add sd st)
      cases b <;> norm_num [enhanced,tariff,OcticScore.rate,hp,h5,extra,units,unitCost,gain]
  · have ea : (-(n:ℤ)-1).natAbs=n+1 := by omega
    have eb : (-(n:ℤ)).natAbs=n := by simp
    have old := Mixed366.scores h h' hx (by omega) (by omega)
      (eb.symm ▸ hf) (ea.symm ▸ hg) p σ
    rw [ea,eb] at old
    obtain ⟨d,hd,sd⟩ := old
    exact ⟨d,fun i => of_local (hd i),by simpa only [enhanced,ite_eq_right hp,add_zero] using sd⟩

end
end Sieve366
#print axioms Sieve366.of_local
#print axioms Sieve366.numeric
#print axioms Sieve366.promo
#print axioms Sieve366.quartic
#print axioms Sieve366.scores
