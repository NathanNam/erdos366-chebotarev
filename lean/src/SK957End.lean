import SK953End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Profile Real
variable {l u h b q r r₀ S δ R C B : ℝ}
set_option maxHeartbeats 4900000
set_option maxRecDepth 26000

theorem recover957 (hs : 0 ≤ S) (hc : 0 ≤ C)
    (h₀ : 0 < r₀) (hr : r₀ ≤ r) (hl : l < r) (hu : r ≤ u)
    (hb : h-b ≤ S+B) (hB : B ≤ C) (hd : R-δ ≤ (C-B)*r₀)
    (he : h ≤ q+C) (hq : extra938 l u h b (S*u+δ) R r ≤ q) :
    h ≤ q + strip953 S C u r := by
  have hp := h₀.trans_le hr
  unfold strip953
  split
  · exact he
  rename_i hn
  rw [abs_of_nonpos (sub_nonpos.mpr hu)] at hn
  have hne : r < u := by
    by_contra! hh
    exact hn ((mul_nonpos_of_nonneg_of_nonpos hs (neg_nonpos.mpr (sub_nonneg.mpr hh))).trans
      (mul_nonneg hc hp.le))
  have hd' := hd.trans (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hB))
  have ht : r*(h-b) ≤ S*u+δ-R := by
    linarith only [not_le.mp hn,hd',mul_le_mul_of_nonneg_left hb hp.le]
  unfold extra938 rise at hq
  rw [ite_eq_left (show r ∈ Set.Ico l u ∩ {x | x*(h-b) ≤ S*u+δ-R} from
    ⟨⟨hl.le,hne⟩,ht⟩)] at hq
  rw [add_zero]
  exact (le_max_right ..).trans hq

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.recover957
