import CofEnd
import BestMark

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
variable {a b M : ℕ} {R : Idx → ℂ} {Z : F} {U : Idx → F} {e : F →ₐ[ℚ] ℂ}
  {V : Idx → Family F} {v : Idx → ℝ}
variable {B : Finset Nat.Primes}

def TopOn (S : Finset Nat.Primes) (x y : F) (T : Family F) : Prop :=
  (Confined S x y T ∧ ∀ p v, permitted (T p v)) ∧
    ∀ p ∈ S, ∀ v, net (T p v) = localTop x y p v

def Best (S : Finset Nat.Primes) (Z : F) (U : Idx → F) (V : Idx → Family F) : Prop :=
  ∀ i, TopOn S (lhsMark U i) (rhsMark Z U i) (V i)

omit [IsGalois ℚ F] in
theorem Best.allowed (hb : Best B Z U V) : allowed B Z U V := fun i => (hb i).1.1

omit [IsGalois ℚ F] in
theorem Best.paid (hb : Best B Z U V) (i : Idx) (p : Nat.Primes) (v : PPlace F p.val)
    (hw : (V i p v).w ≠ 0) :
    p ∈ B ∧ ((V i p v).f.i,(V i p v).f.j) ∈ shortLines ∨
    p ∈ B ∧ (-(V i p v).f.i,-(V i p v).f.j) ∈ shortLines := by
  have hp : p ∈ B := Classical.byContradiction fun h => hw ((hb.allowed i).2 p h v).1
  exact and_or_left.mp ⟨hp,paid_line_mem ((hb i).1.2 p v) hw⟩

omit [IsGalois ℚ F] in
theorem top_exists (hn : Nonrational x y) (ho : Off B x y) : ∃ T, TopOn B x y T := by
  choose W hw using (fun p v => top_attained hn p v)
  have ha : admissible B x y W := fun p _ v => (hw p v).1
  obtain ⟨U,hc,he⟩ := extend_confined ho ha
  refine ⟨U,⟨hc,?_⟩,?_⟩
  · intro p v
    by_cases hp : p ∈ B
    · rw [he p hp]
      exact (hw p v).2.1
    · exact Or.inl (hc.2 p hp v).1
  · intro p hp v
    rw [he p hp]
    exact (hw p v).2.2.1

theorem top_bound (hn : Nonrational x y) {B : Finset Nat.Primes} (ho : Off B x y)
    (ht : admissible B x y T) {U : Family F} (huu : TopOn B x y U) :
      gain B T ≤ Profile366.mass * height B x y + (Asource + Profile366.contact)/2 +
        stableGap x y U := by
  have hc := huu.1
  have hu := hc.1.1
  have hoff := hc.1.2
  have hg (p : Nat.Primes) (hp : p ∉ B) : 0 ≤ netAt U p :=
    sum_nonneg fun v _ => mul_nonneg (Place.weight_pos v.place).le (hoff p hp v).2
  have hs : HasSum (fun p => sourceGain U p - sourceCost U p) (Global366.score U) :=
    (gain_summable hn hu).hasSum.sub (cost_sum hu)
  have hz : HasSum (netAt U) (Global366.score U + Profile366.contact/2) := by
    simpa only [net_eq] using hs.add (allContact.div_const 2)
  have hle := hz.summable.sum_le_tsum B hg
  rw [hz.tsum_eq] at hle
  have eq : gain B T ≤ ∑ p ∈ B, netAt U p := by
    apply sum_le_sum
    intro p hp
    apply sum_le_sum
    intro v _
    apply mul_le_mul_of_nonneg_left _ (Place.weight_pos v.place).le
    obtain ⟨t,_,_,he,hbest⟩ := top_attained hn p v
    rw [huu.2 p hp v,← he]
    exact hbest _ (ht p hp v)
  have hle := eq.trans hle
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
#print axioms TopOn
#print axioms Best
#print axioms Best.allowed
#print axioms Best.paid
#print axioms top_exists
#print axioms top_bound
