import FieldCompressed
import FieldPremium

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

/-- A test domain that imposes no condition on the primes of a-1 above 3. -/
structure Near (a : ℕ) : Prop where
  size : 2^60 ≤ a
  full : Nat.Full 3 a
  two : (a-1).factorization 2 ≠ 1
  three : (a-1).factorization 3 ≠ 1

theorem near_of_full (ha : 2^60 ≤ a) (h3 : Nat.Full 3 a)
    (hb : Nat.Full 2 (a-1)) : Near a := by
  have h2 := gap (by omega : 0 < a-1) hb _ Nat.prime_two
  have ht := gap (by omega : 0 < a-1) hb _ Nat.prime_three
  exact ⟨ha,h3,by omega,by omega⟩

def surplus (a : ℕ) (p : Nat.Primes) :=
  corrected a p - 2/3 * (price (a.factorization p.val) - Profile366.debit p.val) * log p.val

theorem Near.surplus_nonneg (h : Near a) (p : Nat.Primes) :
    0 ≤ surplus a p := by
  have ha := h.size
  have adj : a+1=a-1 ∨ a-1+1=a := .inr (by omega)
  have hzero := Profile366.disjoint (by omega : 0<a-1) adj p.prop
  have hm := gap (by omega) h.full _ p.prop
  unfold surplus
  by_cases hr : (a-1).factorization p.val = 1
  · have h2 : p.val ≠ 2 := fun he => h.two (he ▸ hr)
    have h3 : p.val ≠ 3 := fun he => h.three (he ▸ hr)
    have h4 : p.val ≠ 4 := fun he => (by decide : ¬Nat.Prime 4) (he ▸ p.prop)
    have hp : 5 ≤ p.val := by have := p.prop.two_le; omega
    rw [corrected_single ha hp hr,hzero hr,price_eq]
    norm_num [Profile366.debit,h2,h3]
  have hb := regular_lower (by omega) (by omega) adj h.full hr (usePlan a p.val)
  have hd := row_bound p.val _ _ hzero
  have hl : Profile366.loss (a.factorization p.val) ((a-1).factorization p.val) = 0 := by
    unfold Profile366.loss
    split_ifs <;> omega
  rw [hl,Nat.cast_zero,mul_zero,zero_div,add_zero] at hd
  change price (a.factorization p.val) -
    Profile366.score p.val (a.factorization p.val) ((a-1).factorization p.val)
      (usePlan a p.val) ≤ _ at hd
  rw [corrected,Cost.single,ite_eq_right (by simp [hr]),Nat.cast_one,log_one,mul_zero]
  linarith only [hb,mul_le_mul_of_nonneg_right hd (log_natCast_nonneg p.val)]

theorem surplus_removed (ha : 2^60 ≤ a) (hp : p ∈ arithSet a) (hn : p ∉ costSet a) :
    surplus a p = 0 := by
  obtain ⟨h5,_,hd,_⟩ := cost_free_removed hp hn
  rw [surplus,corrected_removed ha hp hn,Nat.factorization_eq_zero_of_not_dvd hd,price_eq]
  norm_num [Profile366.debit,show p.val≠2 by omega,show p.val≠3 by omega]

#check Near.surplus_nonneg

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms near_of_full
#print axioms surplus
#print axioms Near.surplus_nonneg
#print axioms surplus_removed
