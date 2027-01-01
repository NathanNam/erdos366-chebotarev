import FactorCap

namespace Factor366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w Y : PadicAlgCl p.val} {d t q g : ℝ} {b : ℕ}

variable {X : Qbar} {u v : Fin 4 → Qbar}

theorem reaches (hn : 0<b) (hf : Nat.Full 2 b)
    (ha : ¬p.val ∣ b+1) (h : Factored X u) (h' : Factored (-X) v)
    (hx : X^2=((-(b:ℤ):ℤ):Qbar)) (σ : Qbar →+* PadicAlgCl p.val) :
    ∃ d : Bool × Fin 4 → ℝ,
      (∀ i, hex.Local p 3.87 (σ (pair u v i)) (d i)) ∧ 8 * cap b p ≤ ∑ i, d i := by
  have e : (-(b:ℤ)-1).natAbs=b+1 := by omega
  have eb : (-(b:ℤ)).natAbs=b := by simp
  have hm := Nat.factorization_eq_zero_of_not_dvd ha
  by_cases h3 : p.val=3 ∧ (b%9=4 ∨ 27 ∣ b)
  · have hp := h3.1
    have bound {Z : Qbar} {f : Fin 4 → Qbar} (r : Factored Z f)
        (hs : Z^2=((-(b:ℤ):ℤ):Qbar)) : OcticScore.Gains σ f (-3) := by
      rcases h3.2 with h4 | h27
      · exact four_score r hp h4 (by simpa using hs) σ
      apply OcticScore.deep_root r hs (by omega) hp σ
      rw [eb,hp]
      exact (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mp h27
    obtain ⟨d,hd,ld⟩ := bound h hx
    obtain ⟨f,hf',lf⟩ := bound h' (by rw [neg_sq,hx])
    refine ⟨fun i => if i.1 then d i.2 else f i.2,?_,?_⟩
    · rintro ⟨_ | _,i⟩
      · exact hf' i
      · exact hd i
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [Bool.false_eq_true,ite_false,ite_true,cap,ite_eq_right (by omega : p.val≠2),
      ite_eq_left hp,ite_eq_left h3.2]
    linarith
  have z : (-(b:ℤ)-1).natAbs.factorization p.val=0 := e ▸ hm
  have a := OcticScore.awayAll h hx (by omega) (by omega) (eb.symm ▸ hf) σ z true
  have c := OcticScore.awayAll h' (by rw [neg_sq,hx]) (by omega) (by omega)
    (eb.symm ▸ hf) σ z (!true)
  have y : cap b p = OcticScore.rate (b+1) p := by
    rw [cap,OcticScore.rate,hm]
    by_cases hp : p.val=3
    · norm_num [hp,show ¬(b%9=4 ∨ 27 ∣ b) from fun t => h3 ⟨hp,t⟩]
    by_cases h2 : p.val=2 <;> norm_num [hp,h2]
  rw [y]
  apply OcticScore.pairGains σ (b+1) true
  · rwa [hm]
  · rwa [hm]

end
end Factor366
#print axioms Factor366.reaches
