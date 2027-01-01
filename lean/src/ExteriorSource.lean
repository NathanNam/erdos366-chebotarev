import ExteriorControl
import ExteriorSourceSign

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open GainLink.Packet GainLink NumberField Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {D : Mesh}
  {l m k cap : ℕ} {X : ℝ}

variable {Z : ℕ} (A : Station K M) (R : Ask K Z)

theorem source_mixed (hX : 192 ≤ X) {g d : Aut K} {i : Port} {u v : ℝ}
    (hi : A.hit i g u) (hv : ∀ j, ¬ A.hit j d v) :
    (∑ t ∈ range 2, pairLoss (receives A R t g u) (supplies A R X t g u)
      (receives A R t d v) (supplies A R X t d v)) ≤ bound Z := by
  have hH : (R.H i:ℝ) ≤ Z := by exact_mod_cast R.cap i
  have h1 : (A.extn R.H X d v : ℝ) ≤ 1528 * (Z:ℝ) :=
    by exact_mod_cast A.extn_le R.H R.cap X d v
  have h2 : (A.extn R.L X d v : ℝ) ≤ 1528 * (Z:ℝ) :=
    by exact_mod_cast A.extn_le R.L (fun j => (R.ordered j).trans (R.cap j)) X d v
  have h3 : max ((R.H i:ℝ) - ↑(R.L i + R.bump i g)) 0 ≤ R.H i :=
    max_le (sub_le_self _ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  simp only [sum_range_succ,sum_range_zero,zero_add,receives,supplies,one_ne_zero,
    ↓reduceIte,Station.seed,Station.middle,Station.feed,Pi.add_apply,Station.core_on hi,
    Station.core_off hv,Station.extn_on hX hi,add_zero,Nat.cast_zero]
  rw [pairLoss_one_exterior _ _ (Nat.cast_nonneg _),
    pairLoss_one_exterior _ _ (Nat.cast_nonneg _),sub_zero,sub_zero,
    max_eq_left (sub_nonneg.mpr hH)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hH))
    (mul_le_mul h3 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans ?_
  unfold bound
  exact le_of_eq (by ring)

variable [IsGalois ℚ K]
theorem source_control (hX : 192 ≤ X) (hr : Matched A R) :
    Control A Z 2 (receives A R) (supplies A R X) := by
  constructor
  · intro t _ g d i j u v hi hj hd
    exact source_aligned A R hX hr t hi hj hd
  · intro t _ d v hv
    unfold receives supplies
    split <;> simp [Station.seed,Station.middle,Station.core_off hv]
  · intro t _ d v hv hd h
    unfold receives supplies
    split <;> simp [Station.seed,Station.middle,Station.core_off hv,Station.feed,A.quiet hd hv h]
  · intro g d i u v hi hv
    exact source_mixed A R hX hi hv

theorem source_bound (hX : 192 ≤ X) (hD : A.Supports D X)
    (hM : 385 ≤ (M:ℝ)) (hr : Matched A R) :
    loss D (A.seed Z) (A.extn R.H X) + loss D (A.middle R) (A.feed R X) ≤ rate A Z := by
  simpa [sum_range_succ,receives,supplies] using (source_control A R hX hr).total hD hM

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
#print axioms source_mixed
#print axioms source_control
#print axioms source_bound
