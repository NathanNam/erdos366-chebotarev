import CostChart
import CostOrbit
import CostFreeA
import CostFreeFit
import CostReverseScaled
import CostDisjoint
import CostFreeBalance

/-! Uniform upper limit on how much an ordinary prime can contribute
to the balance. The lower witnesses use legal grid weights. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

namespace Cost
open Real
variable {Z u x y : E} {a m : ℕ} {T : Family E} {r₁ r₃ : ℝ}


def top : ℝ := 0.250277/24

theorem JetOrder.lower {x : ℂ_[p]} (h : JetOrder (p:=p) (prism p) x m) :
    VBound p.val ((prism p).D x) ((m:ℝ)-1) := by
  by_cases hd : p.val ∣ m
  · exact (h.divisible hd).mono (by linarith)
  exact (h.exact hd).bound

theorem balance_upper (ha : 2^60 ≤ a) (hp : 5 ≤ p.val)
    (hm : 3 ≤ a.factorization p.val) (hM : a.factorization p.val ≤ 456)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u))
    (ht : ∀ v : PPlace E p.val, net (T p v) =
      gridMax (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u))) :
    localBalance (1-u) (Z-Z^2*u) T p ≤ top * (a.factorization p.val:ℝ)*log p.val := by
  have hb := cost_disjoint_sum (r₁:=0.41021-0.150471/3) (r₃:=0.19961-0.099806/3)
    hp hn (cost_free_grid_a (by omega) hp hm hz hu) (by
      intro v f _ hf hc
      obtain ⟨t,rfl,hfit⟩ := cost_free_fit hn hc
      obtain ⟨hj,he⟩ := contact_order (by omega) hp hm hz hu hn hf hfit hc
      apply le_trans _ (cost_reverse_scaled hp hfit hf hm hM hj.1 hj.lower)
      rw [he]
      rcases hf with h|h <;> simp [h,rate] <;> exact le_of_eq (by ring))
  obtain ⟨h₁,h₃⟩ := cost_orbit ha hz hu hn hp
  rw [h₁,h₃] at hb
  rw [localBalance,residual,h₁,h₃,Cprime_tail hp,cost_good_height hz hu (by omega),netAt]
  simp only [ht]
  unfold top
  linarith only [hb]

theorem three_upper (ha : 2^60 ≤ a) (hp : 5 ≤ p.val) (hm : a.factorization p.val=3)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u))
    (ht : ∀ v : PPlace E p.val, net (T p v) =
      gridMax (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u))) :
    localBalance (1-u) (Z-Z^2*u) T p ≤ 0.031284625*log p.val := by
  have h := balance_upper ha hp hm.ge (by omega) hz hu hn ht
  rw [hm,Nat.cast_ofNat,top] at h
  linarith only [h]

end Cost
end
end Global366

#print axioms Global366.Cost.balance_upper
#print axioms Global366.Cost.three_upper
