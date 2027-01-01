import SK160End
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

/-- Use the other half of the inclusive intersection test as well as upperHit. -/
theorem old_meets_bounds {κ : ℝ} (hκ : 0 < κ) {I J : Band} {p : Nat.Primes}
    (h : p ∈ meets κ I J) :
    J.lo / (κ * I.hi) ≤ p.val ∧ (p.val:ℝ) ≤ J.hi / (κ * I.lo) := by
  constructor
  · rw [div_le_iff₀ (mul_pos hκ I.hi_pos)]
    exact (upperHit h).trans_eq (by ring)
  · rw [le_div_iff₀ (mul_pos hκ I.pos)]
    obtain ⟨m,_,hm⟩ := mem_biUnion.mp h
    split at hm
    · split at hm
      · obtain rfl := mem_singleton.mp hm
        change (m:ℝ) * (κ * I.lo) ≤ J.hi
        rw [← mul_assoc, mul_comm (m:ℝ)]
        exact (by assumption : κ * (m:ℝ) * I.lo ≤ J.hi ∧ J.lo ≤ κ * m * I.hi).1
      · simp at hm
    · simp at hm

/-- The common scale cancels in the logarithmic width, even if its
size is not bounded independently of G. -/
theorem old_meets_width {κ : ℝ} (hκ : 0 < κ) (I J : Band) :
    Real.log (J.hi / (κ * I.lo)) - Real.log (J.lo / (κ * I.hi)) =
      Calibration.logSize J + Calibration.logSize I := by
  unfold Calibration.logSize
  rw [Real.log_div J.hi_pos.ne' (mul_pos hκ I.pos).ne',
    Real.log_div J.pos.ne' (mul_pos hκ I.hi_pos).ne',
    Real.log_div J.hi_pos.ne' J.pos.ne', Real.log_div I.hi_pos.ne' I.pos.ne',
    Real.log_mul hκ.ne' I.pos.ne', Real.log_mul hκ.ne' I.hi_pos.ne']
  ring

/-- Repetition in a finite cover is harmless for an upper bound
with nonnegative prime weights. -/
theorem old_biUnion_bound (s : Finset Band) (f : Band → Finset Nat.Primes)
    (M : ℝ) (h : ∀ i ∈ s, (∑ p ∈ f i, Real.log p.val / (p.val:ℝ)) ≤ M) :
    (∑ p ∈ s.biUnion f, Real.log p.val / (p.val:ℝ)) ≤ (s.card:ℝ) * M := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, add_comm ((s.card:ℝ) * M)]
    refine le_trans ?_ (add_le_add (h i (mem_insert_self _ _))
      (ih fun j hj => h j (mem_insert_of_mem hj)))
    rw [← sum_union_inter]
    refine le_add_of_nonneg_right (sum_nonneg fun p _ => div_nonneg
      (Real.log_nonneg ?_) (Nat.cast_nonneg _))
    exact_mod_cast p.property.one_lt.le

/-- Old widths eventually fit below G for every fixed logarithmic exponent. -/
theorem old_polylog {C : ℝ} (hC : 0 < C) (k : ℕ) :
    ∀ᶠ G : ℕ in atTop, C * (Real.log G)^k ≤ (G:ℝ) := by
  have e := (Real.isLittleO_pow_log_id_atTop (n := k)).bound (inv_pos.mpr hC)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually e] with G hG
  change ‖(Real.log G)^k‖ ≤ C⁻¹ * ‖(G:ℝ)‖ at hG
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg G : 0 ≤ (G:ℝ))] at hG
  exact (le_inv_mul_iff₀ hC).mp ((le_abs_self _).trans hG)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_meets_bounds
#print axioms Erdos366.Skeleton.Neutral.old_meets_width
#print axioms Erdos366.Skeleton.Neutral.old_biUnion_bound
#print axioms Erdos366.Skeleton.Neutral.old_polylog
