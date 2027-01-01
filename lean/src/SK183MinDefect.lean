import SK183MinLine
import OAI.NumberTheory.Beal.NeutralSubstitution.Coercive

namespace Erdos366.Skeleton.Neutral
open scoped Classical
open Real NumberField Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Module (Basis finrank)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type} [Field K] [NumberField K]

open OAI.NumberTheory.Beal.NeutralSubstitution
variable {I : Type} [Fintype I] (f : I → Row K →ₗ[K] K)

/-- A single mean budget dominates the defects for every fixed form
everywhere. When a form vanishes we can spend its unused budget at
infinity; it will never be selected. -/
theorem defects183 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Row K, ∃ D : Place K → ℝ,
      HasMean D (Fintype.card I * (rowHeight x + C)) ∧
      (∀ v, 0 ≤ D v) ∧
      ∀ (v : Place K) (i : I), f i x ≠ 0 →
        log (Gauge.sup v x) ≤ log (v.abv (f i x)) + D v := by
  obtain ⟨E,hE,hf⟩ := good_sup.lower_finite (P := Place K) f
  let A : Place K → ℝ := fun v => |E v|
  have hA : Light A := hE.abs
  have hnn : 0 ≤ mean A := hasMean_zero.le hA.hasMean (fun v => abs_nonneg _)
  refine ⟨mean A,hnn,?_⟩
  intro x
  let M := rowHeight x + mean A
  let d (i : I) (v : Place K) := if f i x = 0 then arch v M
    else log (Gauge.sup v x) + A v - log (v.abv (f i x))
  have dm (i : I) : HasMean (d i) M := by
    by_cases h : f i x = 0
    · simpa only [d, h, ↓reduceIte] using (hasMean_arch (P := Place K) M)
    · have ht : HasMean (fun v : Place K =>
          log (Gauge.sup v x) + A v - log (v.abv (f i x))) (M - 0) :=
        ((good_sup.hasMean_height x).add hA.hasMean).sub (hasMean_log _)
      simpa only [d,h,↓reduceIte,sub_zero] using ht
  have dn (v : Place K) (i : I) : 0 ≤ d i v := by
    dsimp only [d]
    split
    · exact arch_nonneg _ (add_nonneg (rowHeight_nonneg x) hnn)
    · rename_i h
      have ht := log_le_of_le_exp_mul (v.abv.pos h) (hf v x i)
      exact sub_nonneg.mpr (ht.trans (add_le_add le_rfl (le_abs_self _)))
  refine ⟨fun v => ∑ i, d i v, ?_, fun v => Finset.sum_nonneg fun i _ => dn v i, ?_⟩
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (hasMean_sum (s := Finset.univ) (f := d) (m := fun _ => M) (fun i _ => dm i))
  · intro v i hi
    have hl : d i v ≤ ∑ j, d j v :=
      Finset.single_le_sum (f := fun j => d j v) (fun j _ => dn v j) (Finset.mem_univ i)
    have hdi : d i v = log (Gauge.sup v x) + A v - log (v.abv (f i x)) := ite_eq_right hi
    rw [hdi] at hl
    have hn : 0 ≤ A v := abs_nonneg _
    linarith only [hn,hl]

/-- One coefficient can be used at each place, changing both the form
and the chosen set of places with the unknown line. No additional
constant is paid for the number of places. -/
theorem switch183 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Row K) {r : Place K → ℝ} {m}, HasMean r m →
      (∀ v, log (Gauge.sup v x) ≤ r v ∨
        ∃ i, f i x ≠ 0 ∧ log (v.abv (f i x)) ≤ r v) →
      rowHeight x ≤ m + Fintype.card I * (rowHeight x + C) := by
  obtain ⟨C,hC,hd⟩ := defects183 f
  refine ⟨C,hC,?_⟩
  intro x r m hm hv
  obtain ⟨D,hD,hn,hl⟩ := hd x
  refine (good_sup.hasMean_height x).le (hm.add hD) fun v => ?_
  rcases hv v with h | ⟨i,hi,he⟩
  · exact h.trans (le_add_of_nonneg_right (hn v))
  · exact (hl v i hi).trans (add_le_add he le_rfl)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.defects183
#print axioms Erdos366.Skeleton.Neutral.switch183
