import FieldBridge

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

theorem Realizes.row_lower (h : Realizes a b e Z U) {g : ℝ}
    (hin : Inside Idx (coverPoly (orient a b)) p g) :
    2/3 * g * log p.val ≤ primeValue (orient a b) p := by
  have hw : ∃ v : PPlace F p.val, True := by
    by_contra! hh
    have hz : (∑ v : PPlace F p.val, v.place.weight) = 0 :=
      sum_eq_zero (fun v _ => False.elim (hh v))
    rw [sum_weights] at hz
    exact one_ne_zero hz
  obtain ⟨v,_⟩ := hw
  obtain ⟨u,hu,hs⟩ := local_list e _ U h.poly Z h.zeta p v hin
  have hstep (i : Idx) (_ : i ∈ (univ : Finset Idx)) :
      2/3 * u i * log p.val ≤ adjusted (lhsMark U i) (rhsMark Z U i) p v := by
    obtain ⟨t,ht,hl⟩ := pick_price (hu i) (cells _)
    obtain ⟨j,_,_,he,hbest⟩ := top_attained (h.nr i) p v
    have ht' := (hbest t ht).trans_eq he
    rw [norm_atPlace,norm_atPlace,Profile366.mass] at hl
    unfold adjusted logSize lhsMark rhsMark Profile366.mass
    unfold lhsMark rhsMark at ht'
    linarith only [ht',hl]
  have hb := sum_le_sum hstep
  rw [← sum_mul,← mul_sum] at hb
  rw [cardIdx] at hs
  push_cast at hs
  rw [← place_eq h.zeta h.poly p v]
  linarith only [hb,mul_le_mul_of_nonneg_right hs (log_natCast_nonneg p.val)]

theorem regular_lower (ha : 36 ≤ a) (bp : 0 < b) (adj : a+1=b ∨ b+1=a)
    (h3 : Nat.Full 3 a) (hr : b.factorization p.val ≠ 1) (w : Pair × Pair) :
    2/3 * Profile366.score p.val (a.factorization p.val) (b.factorization p.val) w *
      log p.val ≤ primeValue (orient a b) p := by
  obtain ⟨E,ff,nf,f,z,u,h⟩ := realizes_exists ha b
  obtain ⟨h1,h2⟩ := orientation p (by omega) bp adj
  exact h.row_lower (inside (regular atTwoComplete atThreeComplete
    (gap (by omega) h3 _ p.prop) (by omega) h1 h2 w))

#check regular_lower

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms Realizes.row_lower
#print axioms regular_lower
