import AbelRange

namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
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

def Confined (S : Finset Nat.Primes) (x y : F) (U : Family F) : Prop :=
  Wdata x y U ∧ ∀ p ∉ S, ∀ v, (U p v).w = 0 ∧ 0 ≤ net (U p v)

section
variable {E : Type} [Field E] [NumberField E]
theorem extend_confined {x y : E} {S : Finset Nat.Primes} {T : Family E} (ho : Off S x y)
    (hi : admissible S x y T) :
    ∃ U : Family E, Confined S x y U ∧ (∀ p ∈ S, U p = T p) := by
  have chooseOff (p : Nat.Primes) (v : PPlace E p.val) : ∃ t : Test p,
      Fits t (atPlace p v x) (atPlace p v y) ∧ (p ∈ S → t=T p v) ∧
      (p ∉ S → t.w=0 ∧ 0 ≤ net t) := by
    by_cases hp : p ∈ S
    · exact ⟨_,hi p hp v,fun _ => rfl,fun h => False.elim (h hp)⟩
    obtain ⟨t,ht,hw,hg⟩ := free_gain (ho p hp v) (cells _)
    exact ⟨t,ht,fun h => False.elim (hp h),fun _ => ⟨hw,hg⟩⟩
  choose U hU using chooseOff

  exact ⟨U,⟨⟨fun p v => (hU p v).1,S,fun p hp v => ((hU p v).2.2 hp).1⟩,
    fun p hp v => (hU p v).2.2 hp⟩,
    fun p hp => funext (fun v => (hU p v).2.1 hp)⟩
end

def stableGap (x y : F) (U : Family F) : ℝ :=
  if SlotStable x y U then GainLink.charge U - GainLink.allowance x y else 0

theorem finite_bound (hn : Nonrational x y) {B : Finset Nat.Primes} (ho : Off B x y)
    (ht : admissible B x y T) :
    ∃ U : Family F, Confined B x y U ∧
      gain B T ≤ Profile366.mass * height B x y + (Asource + Profile366.contact)/2 +
        stableGap x y U := by
  obtain ⟨U,hc,he⟩ := extend_confined ho ht
  have hu := hc.1
  refine ⟨U,hc,?_⟩
  have hg (p : Nat.Primes) (hp : p ∉ B) : 0 ≤ netAt U p :=
    sum_nonneg fun v _ => mul_nonneg (Place.weight_pos v.place).le (hc.2 p hp v).2
  have hs : HasSum (fun p => sourceGain U p - sourceCost U p) (Global366.score U) :=
    (gain_summable hn hu).hasSum.sub (cost_sum hu)
  have hz : HasSum (netAt U) (Global366.score U + Profile366.contact/2) := by
    simpa only [net_eq] using hs.add (allContact.div_const 2)
  have hle := hz.summable.sum_le_tsum B hg
  rw [hz.tsum_eq] at hle
  have eq : (∑ p ∈ B, netAt U p) = gain B T := by
    apply sum_congr rfl
    intro p hp
    rw [netAt,he p hp]
  rw [eq] at hle
  unfold stableGap
  split
  · rw [GainLink.charge,GainLink.allowance,hs.tsum_eq,Rsource_eq,height_eq B ho]
    linarith only [hle]
  · rename_i h
    have hq := estimate_score.mp (unstable_estimate hn hu (mt (slotStable_iff hn).mpr h))
    rw [height_eq B ho] at hq
    linarith only [hle,hq]

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms Confined
#print axioms extend_confined
#print axioms stableGap
#print axioms finite_bound
