import C64Simple
import C64Energy

namespace Erdos366.Columns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Profile MeasureTheory
variable {q : ℝ} {s : Set ℝ}

/-- Multiplicative coordinates for simplicity modulo log q.
The exceptional set is measured with logarithmic Haar measure. -/
def SimpleBand (q : ℝ) (s : Set ℝ) : Prop :=
  ∀ᵐ r ∂logHaar, ∀ i j : ℤ, q^i*r ∈ s → q^j*r ∈ s → i = j

theorem unique_interval (hq : 1 < q) {r : ℝ} (hr : 0 < r)
    {i j : ℤ} (hi : q^i*r ∈ Ico 1 q) (hj : q^j*r ∈ Ico 1 q) : i = j := by
  have hq0 := zero_lt_one.trans hq
  have h {a b : ℤ} (ha : 1 ≤ q^a*r) (hb : q^b*r < q) : b ≤ a := by
    by_contra! hn
    apply hb.not_ge
    calc
      q ≤ q * (q^a*r) := le_mul_of_one_le_right hq0.le ha
      _ = q^(a+1)*r := by rw [zpow_add_one₀ hq0.ne',mul_comm (q^a) q,mul_assoc]
      _ ≤ q^b*r := mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ hq.le hn) hr.le
  exact le_antisymm (h hj.1 hi.2) (h hi.1 hj.2)

def piece (q : ℝ) (s : Set ℝ) (i : ℤ) := Ico 1 q ∩ ((fun r => q^i*r) ⁻¹' s)
def slice (q : ℝ) (s : Set ℝ) (i : ℤ) := s ∩ ((fun r => q^(-i)*r) ⁻¹' Ico 1 q)

theorem piece_distinct (hi : SimpleBand q s) :
    Pairwise (Function.onFun (AEDisjoint logHaar) (piece q s)) := by
  intro i j h
  have hc : ∀ᵐ r ∂logHaar, r ∉ piece q s i ∩ piece q s j :=
    hi.mono fun r hr hm => h (hr i j hm.1.2 hm.2.2)
  simpa [AEDisjoint] using ae_iff.mp hc

theorem slice_distinct (hs : IsBand s) (hq : 1 < q) :
    Pairwise (Function.onFun Disjoint (slice q s)) := by
  intro i j h
  exact disjoint_left.mpr fun _ hi hj =>
    h (neg_injective (unique_interval hq (hs.pos hi.1) hi.2 hj.2))

theorem entire (hs : IsBand s) (hq : 1 < q) : (⋃ i : ℤ, slice q s i) = s := by
  refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
  intro r hr
  obtain ⟨i,hi⟩ := covers_Ico hq zero_lt_one r (hs.pos hr)
  rw [mul_one] at hi
  exact mem_iUnion.mpr ⟨-i,hr,by simpa using hi⟩

theorem piece_mass (s : Set ℝ) (hq : 1 < q) (i : ℤ) :
    logHaar (piece q s i) = logHaar (slice q s i) := by
  have hp := zero_lt_one.trans hq
  rw [← logHaar_preimage_mul (zpow_pos hp i) (slice q s i)]
  congr 1
  ext r
  simp only [piece,slice,mem_inter_iff,mem_preimage,← mul_assoc,zpow_neg,
    inv_mul_cancel₀ (zpow_ne_zero i hp.ne'),one_mul,and_comm]

theorem width_positive (hs : IsBand s) (h : 0 < logHaar s) : 0 < width s := by
  obtain ⟨l,hl,hsub⟩ := hs.lower
  apply (setIntegral_pos_iff_support_of_nonneg_ae _
    ((logHaar_integrableOn_Ici_inv hl).mono_set hsub)).mpr
  · exact h.trans_le (measure_mono fun r hr => ⟨inv_ne_zero (hs.pos hr).ne',hr⟩)
  · exact (ae_restrict_mem hs.measurable).mono fun _ hr => (inv_pos.mpr (hs.pos hr)).le

end
end Erdos366.Columns
