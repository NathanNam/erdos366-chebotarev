import FullCross
import FullIsolate
import FullExact

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal Factor366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w z Y ω : PadicAlgCl p.val} {d t q g : ℝ} {n : ℕ}

open Real Spectral
variable {X : Qbar} {u v : Fin 4 → Qbar}

/-- Necessary bounds for every positively scoring flag under the correction
condition required by Ready. The variable q is the spectral parameter. -/
def Boxed (p : Nat.Primes) (w : PadicAlgCl p.val) : Prop :=
  ∀ (q g : ℝ) (hq : 1<q), q≤4 → 0<g → ∀ (ω z : PadicAlgCl p.val), hex.Root ω → z^3=w →
    hex.corr ω z ≤ hex.vd p.val * log p.val →
    ∀ F : Flag, F.FitsLocal (hex.row ω z) →
    Credible F (hex.penalty F) q hq (g*log p.val - 2*hex.corr ω z) →
    F.c ≤ 3*log p.val ∧ F.d ≤ 2*log p.val

def Profile (p : Nat.Primes) (r : Fin 4 → PadicAlgCl p.val) (b : Bool) : Prop :=
  ∃ i, JExact (r i-ε b) 3 2 ∧ JExact (r i) 0 0 ∧
    (∀ d, JBound (r i-ε b) 3 d → d≤2) ∧ Boxed p (r i) ∧
    ∀ j, j≠i → ∀ q g, 1<q → (Ready hex p q (r j) g ∨ Ready hex p q (r j)⁻¹ g) → g≤0

theorem profile (hp : 3<p.val) (ha : (n+1).factorization p.val=3)
    (h : Factored X u) (σ : Qbar →+* PadicAlgCl p.val)
    (hsq : (σ X)^2=-(n:PadicAlgCl p.val)) (b : Bool)
    (hc : JExact (8*(σ X+ε b)) 3 2) :
    Profile p (fun i => σ (u i)) b := by
  obtain ⟨i,ht,hw,ho⟩ := isolate hp b hc (fun i => σ (u i))
    (h.eq_flag σ b) (h.exact_flag σ b hc.val)
  refine ⟨i,ht,hw,fun _ hd => no_extra hp ha hsq b (h.eq_flag σ b i) hw hd,?_,?_⟩
  · intro q g hq hu hg ω z hω he hcorr F hf hcred
    apply flag_limits hp ha hsq b (h.eq_flag σ b i) hw ht hω he F hf
    have hv : hex.vd p.val=0 := by simp [vd,wild,Shape.n,show p.val≠3 by omega]
    rw [hv,zero_mul] at hcorr
    exact cheap hu hcred (by linarith [mul_pos hg (log_prime_pos p.val)])
  · intro j hj q g hq hr
    apply tame_cap hp hq (ho j hj)
    exact hr.elim id fun h' => Full366.reverse h' (.inl (by simpa [VExact] using (ho j hj).1))

theorem both (hp : 3<p.val) (ha : (n+1).factorization p.val=3)
    (h : Factored X u) (h' : Factored (-X) v) (hx : X^2=((-(n:ℤ):ℤ):Qbar))
    (σ : Qbar →+* PadicAlgCl p.val) :
    ∃ b, Profile p (fun i => σ (u i)) b ∧ Profile p (fun i => σ (v i)) (!b) := by
  have hh : (σ X)^2=(-(n:ℤ):ℤ) := by rw [← map_pow,hx]; simp
  have hr := OcticInput.prod hh (by omega)
  rw [show (-(n:ℤ)-1).natAbs=n+1 by omega,ha,Nat.cast_ofNat] at hr
  obtain ⟨b,hc⟩ := OcticInput.select (by norm_num : (3:ℝ)≤3) hr
  norm_num [OcticInput.shift,show p.val≠2 by omega] at hc
  exact ⟨b,profile hp ha h σ (by simpa using hh) b hc,
    profile hp ha h' σ (by rw [map_neg,neg_sq]; simpa using hh) (!b)
      (by rw [map_neg,negflag]; exact hc.neg)⟩

end
end Full366
#print axioms Full366.profile
#print axioms Full366.both
