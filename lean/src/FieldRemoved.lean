import FieldMean
import FieldPrice

namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {F : Type} [Field F] [NumberField F] {a b M : ℕ} {R : Idx → ℂ}
  {Z : F} {U : Idx → F} {e : F →ₐ[ℚ] ℂ} {V : Idx → Family F}
  {x y : F} {A : ℤ} {p : Nat.Primes} {δ : ℝ}
open Real

theorem Realizes.prime_constant (h : Realizes a (a-1) e Z U) (hp : 5 ≤ p.val)
    (hc : ∀ i, ∀ v : PPlace F p.val, localTop (lhsMark U i) (rhsMark Z U i) p v = δ) :
    primeValue (orient a (a-1)) p = δ := by
  have he (i : Idx) : weightedPeak (lhsMark U i) (rhsMark Z U i) p = δ := by
    have ht : heightAt (lhsMark U i) (rhsMark Z U i) p = 0 := cost_good_height h.zeta (h.pred i) (by omega : p.val ≠ 3)
    rw [weighted_eq,ht]
    simp only [hc,← sum_mul,sum_weights,one_mul,mul_zero,sub_zero]
  rw [← h.prime]
  simp only [he,sum_const,card_univ,cardIdx,nsmul_eq_mul]
  push_cast
  ring

theorem prime_single (ha : 2^60 ≤ a) (hp : 5 ≤ p.val)
    (hm : (a-1).factorization p.val = 1) :
    primeValue (orient a (a-1)) p = -(4/15)*log p.val := by
  obtain ⟨E,ff,nf,f,z,u,h⟩ := realizes_exists (show 36 ≤ a by omega) (a-1)
  exact h.prime_constant hp (fun i => top_single ha hp hm h.zeta (h.pred i) (h.nr i))

theorem prime_removed (ha : 2^60 ≤ a) (hp : p ∈ arithSet a) (hn : p ∉ costSet a) :
    primeValue (orient a (a-1)) p = -(4/15)*log (Cost.single a p) := by
  obtain ⟨hp5,hd,_,hx⟩ := cost_free_removed hp hn
  obtain ⟨E,ff,nf,f,z,u,h⟩ := realizes_exists (show 36 ≤ a by omega) (a-1)
  exact h.prime_constant hp5 (fun i => top_removed ha hp5 hd hx h.zeta (h.pred i) (h.nr i))

theorem prime_repeated (ha : 2^60 ≤ a) (hp : 5 ≤ p.val)
    (hm : 2 ≤ (a-1).factorization p.val) :
    0 ≤ primeValue (orient a (a-1)) p := by
  have hd := (p.prop.dvd_iff_one_le_factorization (by omega : a-1≠0)).mpr (by omega)
  obtain ⟨E,ff,nf,f,z,u,h⟩ := realizes_exists (show 36 ≤ a by omega) (a-1)
  rw [← h.prime]
  apply div_nonneg _ (by norm_num)
  apply sum_nonneg
  intro i _
  have ht : heightAt (lhsMark u i) (rhsMark z u i) p = 0 := cost_good_height h.zeta (h.pred i) (by omega : p.val ≠ 3)
  rw [weighted_eq,ht,mul_zero,sub_zero]
  exact sum_nonneg (fun v _ => mul_nonneg (Place.weight_pos _).le
    (top_repeated ha hp hd hm h.zeta (h.pred i) (h.nr i) v))

#check prime_removed
#check prime_single

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms Realizes.prime_constant
#print axioms prime_single
#print axioms prime_removed
#print axioms prime_repeated
