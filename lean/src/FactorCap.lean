import FactorThree
import FactorTwo

namespace Factor366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w Y : PadicAlgCl p.val} {d t q g : ℝ} {b : ℕ}

/-- Normalized optimum for primes away from a=b+1. -/
def cap (b : ℕ) (p : Nat.Primes) : ℝ :=
  if p.val=2 then -1 else
  if p.val=3 then (if b%9=4 ∨ 27 ∣ b then -3/4 else -1) else 0

def limit (b : ℕ) (p : Nat.Primes) (t : ℝ) : ℝ :=
  if p.val=2 then -1 else
  if p.val=3 then -1/2 - slope b*t else 0

theorem point_cap (hn : 0<b) (hf : Nat.Full 2 b)
    (ha : ¬p.val ∣ b+1) (hsq : Y^2 = -(b:PadicAlgCl p.val))
    (eq : w^4-8*Y*w^3+18*w^2-27=0) (hw : VExact p.val w t)
    (hg : hex.Local p q w g) : g ≤ limit b p t ∧ g ≤ 0 := by
  unfold limit
  by_cases h2 : p.val=2
  · rw [ite_eq_left h2]
    rw [h2] at ha
    have h4 : 4 ∣ b := hf 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega,hn.ne'⟩)
    have k := binary_max h2 hn h4 hsq eq hg
    exact ⟨k,by linarith⟩
  rw [ite_eq_right h2]
  by_cases h3 : p.val=3
  · rw [ite_eq_left h3]
    obtain ⟨_,_,h⟩ := inactive h2 hn hf ha hsq eq hw hg
    have lo := h.trans (min_le_left _ _)
    norm_num [h3,vd,wild,Shape.n] at lo
    exact ⟨ternary_max h3 hn hf (by rwa [h3] at ha) hsq eq hw hg, by linarith⟩
  rw [ite_eq_right h3]
  have h := ordinary_max (by have := p.property.two_le; omega) hn hf ha hsq eq hg
  exact ⟨h,h⟩

theorem retune {q' : ℝ} (h : hex.Local p q w g) (hg : g ≤ 0) :
    hex.Local p q' w g := by
  cases h with
  | inactive a b c => exact Local.inactive a b c
  | light f h hm hc => exact Local.light f h hm hc
  | active f c d h hm hc hd h0 he _ =>
    refine Local.light f h hm ?_
    rw [min_eq_left (h0.trans hd),add_zero]
    apply hg.trans
    unfold vf vd wild
    split_ifs <;> norm_num

variable {X : Qbar} {u v : Fin 4 → Qbar}

theorem sum_limit (h : Factored X u) (h' : Factored (-X) v)
    (σ : Qbar →+* PadicAlgCl p.val) :
    ∑ i, limit b p (padVal (σ (pair u v i))) = 8 * cap b p := by
  by_cases h2 : p.val=2
  · norm_num [limit,cap,h2,Finset.sum_const]
  by_cases h3 : p.val=3
  · simp only [limit,cap,ite_eq_right h2,ite_eq_left h3]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,pair_sum h h' p σ,ite_eq_left h3]
    unfold slope
    split_ifs <;> norm_num [Finset.sum_const]
  simp [limit,cap,h2,h3]

end
end Factor366
#print axioms Factor366.point_cap
#print axioms Factor366.retune
#print axioms Factor366.sum_limit
