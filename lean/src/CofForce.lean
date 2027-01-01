import CofLower
import CofBatch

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

/-- The offending family can be chosen before the common degree, and works
for every simultaneous choice of records at every sufficiently large even degree. -/
theorem persistent_obstruction (ha : 2^60 ≤ a) (h : Neighbours a b) (hr : RootList a b R)
    (hp : 0 < ε) :
    ∃ m₀ : ℕ, ∀ M : ℕ, m₀ ≤ M → M.Prime →
    ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
      (f : E →ₐ[ℚ] ℂ) (z : E) (u : Idx → E), Lifts (orient a b) M R f z u →
    ∃ V, allowed (support a b) z u V ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → 0 < n → Even n →
      (∃ v, Batch z u V n ε v) ∧
      ∀ v, Batch z u V n ε v →
        Review.tolerance a - (0.023835 + ε) ≤ meanDeficit z u V v := by
  obtain ⟨m₀,hm⟩ := large_costs hr hp
  refine ⟨m₀,?_⟩
  intro M hM hpr E ff nf gf f z u hl
  obtain ⟨n₀,hc⟩ := hm M hM hpr E f z u hl
  obtain ⟨W,hw,hg⟩ := forcing_tests ha h hr hl
  refine ⟨W,hw,n₀,?_⟩
  intro n hnn hn he
  refine ⟨batch_exists hw (hc n hnn hn he),?_⟩
  intro v hv
  linarith only [hg,batch_bound (nr_lifts hr hl) hw hn he hv hp.le]

/-- A single stable mark is forced, fixed before choosing degrees or records. -/
theorem one_mark (ha : 2^60 ≤ a) (h : Neighbours a b) (hr : RootList a b R)
    (hl : Lifts (orient a b) M R e Z U) (ht : 0 < Review.tolerance a) :
    ∃ (W : Idx → Family F) (i : Idx), allowed (support a b) Z U W ∧
      SlotStable (lhsMark U i) (rhsMark Z U i) (W i) ∧
      ∀ n, 0 < n → Even n → ∀ ε v : ℝ,
        Recorded (lhsMark U i) (rhsMark Z U i) (W i) n ε v →
        Review.tolerance a - (0.023835 + ε) ≤ v := by
  obtain ⟨W,hw,hg⟩ := forcing_tests ha h hr hl
  have hh : ∃ i, Review.tolerance a ≤ stableGap (lhsMark U i) (rhsMark Z U i) (W i) := by
    by_contra! he
    have hs := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun i _ => he i)
    rw [sum_const,card_univ,cardIdx,nsmul_eq_mul] at hs
    unfold gapSum at hg
    norm_num at hs
    linarith only [hg,hs]
  obtain ⟨i,hi⟩ := hh
  unfold stableGap at hi
  split at hi
  · rename_i hs
    refine ⟨W,i,hw,hs,?_⟩
    intro n hn he ε v hv
    linarith only [hi,record_bound (nr_lifts hr hl i) (hw i).1 hn he hv]
  · exact False.elim ((not_le.mpr ht) hi)

#check persistent_obstruction
#check one_mark

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms persistent_obstruction
#print axioms one_mark
