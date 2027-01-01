import CofConfined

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
variable {A : ℤ} {S : Finset Nat.Primes}

def lhsMark (U : Idx → F) (i : Idx) : F := 1-U i
def rhsMark (Z : F) (U : Idx → F) (i : Idx) : F := Z-Z^2*U i

def gapSum (Z : F) (U : Idx → F) (V : Idx → Family F) :=
  ∑ i, stableGap (lhsMark U i) (rhsMark Z U i) (V i)

def allowed (S : Finset Nat.Primes) (Z : F) (U : Idx → F) (V : Idx → Family F) : Prop :=
  ∀ i, Confined S (lhsMark U i) (rhsMark Z U i) (V i)

theorem joint_average (e : F →ₐ[ℚ] ℂ) (Z : F) (U : Idx → F)
    (hR : ∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-e (U i)))
    (hz : Z^2+Z+1=0) (hn : ∀ i, notReal (e Z) (e (U i)))
    (g : Nat.Primes → ℝ)
    (hin : ∀ p ∈ S, Inside Idx (coverPoly A) p (g p))
    (hout : ∀ p : Nat.Primes, p ∉ S → Outside Idx (coverPoly A) p) :
    ∃ V : Idx → Family F, allowed S Z U V ∧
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
  have obtainOne (i : Idx) : ∃ V : Family F, Confined S (lhsMark U i) (rhsMark Z U i) V ∧
      mass/2 * combined S (t i) - Profile366.contact/2 ≤
        mass * (archMean (lhsMark U i) (rhsMark Z U i) +
          3/4 * stableGap (lhsMark U i) (rhsMark Z U i) V) +
            (Spectral93.C+Spectral93.Dplus)/2 := by
    have hnr : Nonreal e (1-U i) (Z-Z^2*U i) := by simpa [Nonreal,notReal] using hn i
    have ho : Off S (1-U i) (Z-Z^2*U i) :=
      fun p hp v => off_list e _ U hR Z hz p v (hout p hp) i
    have hi : On S (1-U i) (Z-Z^2*U i) (t i) := fun p hp v => (hu p v hp).1 i
    obtain ⟨T,hT,hb⟩ := cover_prices hi
    obtain ⟨V,hv,hprice⟩ := finite_bound (nonrational hnr) ho hT
    refine ⟨V,hv,?_⟩
    rw [Asource_eq,height] at hprice
    unfold lhsMark rhsMark
    unfold mass at hprice hb ⊢
    linarith only [hprice,hb]
  choose V hv hprice using obtainOne
  refine ⟨V,hv,?_⟩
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
#print axioms lhsMark
#print axioms rhsMark
#print axioms gapSum
#print axioms allowed
#print axioms joint_average
