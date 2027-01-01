import FieldSurplus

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

def archSpare (a : ℕ) :=
  (2/3) * (log a / 12 + (log 2 + log 3)/2 - 0.63375 - Profile366.arch a (a-1)) -
    (Asource + Profile366.contact)/2

theorem archSpare_bounds (ha : 2^60 ≤ a) : 0 ≤ archSpare a ∧ archSpare a ≤ 0.0069 := by
  obtain ⟨K,fk,nk,f,z,u,h⟩ := realizes_exists (show 36 ≤ a by omega) (a-1)
  have hs := sum_nonneg (s:=univ) (fun i _ =>
    triangle_lower ha h.zeta (h.pred i) (h.nr i))
  simp only [triangleLoss,sum_sub_distrib,sum_const,card_univ,cardIdx,nsmul_eq_mul,
    arch_sum f _ u h.poly z h.zeta] at hs
  push_cast at hs
  rw [archSpare,Asource_eq,Profile366.contact]
  constructor
  · linarith only [arch_upper (b:=a-1) ha,Spectral93.fee_sharp]
  · linarith only [fee_lower,h.average,hs]

theorem surplus_sum (ha : 2^60 ≤ a) :
    (∑ p ∈ costSet a, surplus a p) = (∑ p ∈ costSet a, corrected a p) -
      (2/3)*(log a/12 + Weighted93.slope*log (weight a)/2 -
        (0.09375*log 2+0.60*log 3)) := by
  have h : (∑ p ∈ costSet a, surplus a p) = ∑ p ∈ arithSet a, surplus a p :=
    sum_subset (filter_subset _ _) (fun _ h n => surplus_removed ha h n)
  have hc : (∑ p ∈ costSet a, corrected a p) = ∑ p ∈ arithSet a, corrected a p :=
    sum_subset (filter_subset _ _) (fun _ h n => corrected_removed ha h n)
  have hs : ∀ f : ℕ → ℝ, (∑ p ∈ arithSet a, f p.val) = ∑ p ∈ primes a (a-1), f p :=
    fun f => Finset.sum_subtype_of_mem f (fun _ hp => prime_mem hp)
  rw [h,hc,← price_sum (a:=a) (b:=a-1) (by omega),← charge_sum a (a-1),
    ← hs (fun p => price (a.factorization p) * log p),← hs (fun p => Profile366.debit p * log p)]
  simp only [surplus,mul_assoc,sub_mul,sum_sub_distrib,← mul_sum]

theorem split_value (ha : 2^60 ≤ a) :
    reducedValue a = Review.tolerance a + archSpare a + ∑ p ∈ costSet a, surplus a p := by
  rw [surplus_sum ha,reducedValue,Review.tolerance,archSpare,Profile366.mass]
  ring

theorem Near.floor (h : Near a) : Review.tolerance a ≤ reducedValue a := by
  rw [split_value h.size]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (archSpare_bounds h.size).1)
    (sum_nonneg fun p _ => h.surplus_nonneg p)

#check split_value
#check Near.floor

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms archSpare
#print axioms archSpare_bounds
#print axioms surplus_sum
#print axioms split_value
#print axioms Near.floor
