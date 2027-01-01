import CofTop

namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open MeasureTheory
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  {x y : F} {T : Family F} {n : ℕ} {ε τ : ℝ}
variable {a b M : ℕ} {R : Idx → ℂ} {Z : F} {U : Idx → F} {e : F →ₐ[ℚ] ℂ}
  {V : Idx → Family F} {v : Idx → ℝ}
variable {A : ℤ} {S : Finset Nat.Primes}
theorem max_average (e : F →ₐ[ℚ] ℂ) (Z : F) (U : Idx → F)
    (hR : ∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-e (U i)))
    (hz : Z^2+Z+1=0) (hn : ∀ i, notReal (e Z) (e (U i)))
    (g : Nat.Primes → ℝ)
    (hin : ∀ p ∈ S, Inside Idx (coverPoly A) p (g p))
    (hout : ∀ p : Nat.Primes, p ∉ S → Outside Idx (coverPoly A) p)
    {V : Idx → Family F} (hmax : Best S Z U V) :
      mass/2 * (∑ p ∈ S, g p * Real.log p.val) - Profile366.contact/2 ≤
        mass/2*((∑ i, Real.log (archSq (e Z) (e (U i)))) / 24) +
          (Spectral93.C+Spectral93.Dplus)/2 + gapSum Z U V/24 := by
  have hh (p : Nat.Primes) (v : PPlace F p.val) :
      ∃ t : Idx → ℝ, p ∈ S →
        (∀ i, Local p (atPlace p v (1-U i)) (atPlace p v (Z-Z^2*U i)) (t i)) ∧
        (Fintype.card Idx:ℝ)*g p ≤ ∑ i, t i := by
    by_cases hp : p ∈ S
    · obtain ⟨t,ht⟩ := local_list e _ U hR Z hz p v (hin p hp)
      exact ⟨t,fun _ => ht⟩
    · exact ⟨fun _ => 0,fun h => False.elim (hp h)⟩
  choose u hu using hh
  let t : Idx → Gains F := fun i p v => u p v i
  have obtainOne (i : Idx) : 
      mass/2 * combined S (t i) - Profile366.contact/2 ≤
        mass * (archMean (lhsMark U i) (rhsMark Z U i) +
          3/4 * stableGap (lhsMark U i) (rhsMark Z U i) (V i)) +
            (Spectral93.C+Spectral93.Dplus)/2 := by
    have hnr : Nonreal e (1-U i) (Z-Z^2*U i) := by simpa [Nonreal,notReal] using hn i
    have ho : Off S (1-U i) (Z-Z^2*U i) :=
      fun p hp v => off_list e _ U hR Z hz p v (hout p hp) i
    have hi : On S (1-U i) (Z-Z^2*U i) (t i) := fun p hp v => (hu p v hp).1 i
    obtain ⟨T,hT,hb⟩ := cover_prices hi
    have hprice := top_bound (nonrational hnr) ho hT (hmax i)
    rw [Asource_eq,height] at hprice
    unfold lhsMark rhsMark
    unfold mass at hprice hb ⊢
    linarith only [hprice,hb]
  have hprice := obtainOne
  let L := fun i => archMean (lhsMark U i) (rhsMark Z U i) +
    3/4 * stableGap (lhsMark U i) (rhsMark Z U i) (V i)
  have h := average_ineq (S:=S) (b:=g) t L (fun p hp v => (hu p v hp).2) hprice
  dsimp only [L,lhsMark,rhsMark] at h
  rw [sum_add_distrib,arch_sum e _ U hR Z hz,← mul_sum,cardIdx,
    show ((24:ℕ):ℝ)=24 by norm_num] at h
  unfold gapSum lhsMark rhsMark
  unfold mass at h ⊢
  linarith only [h]

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms max_average
