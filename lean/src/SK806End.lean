import SK803End
import SK805End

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


open Real Finset Matrix Erdos366.Register
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000

theorem ends806 {k : ℕ} (s : Spacing.Data k) (i : Fin k) :
    0 < s.p i ∧ 0 < s.q i ∧ s.p i - s.q i = s.m i := by
  unfold Spacing.Data.p Spacing.Data.q Spacing.Data.m
  split
  · next h => exact ⟨neg_pos.mpr ((s.width i).trans h),neg_pos.mpr h,by ring⟩
  · next h =>
      have ha := (s.side i).resolve_left h
      exact ⟨ha.trans (s.width i),ha,rfl⟩

theorem heads806 {k : ℕ} (s : Spacing.Data k) {Z : ℝ} (hz : 0 < Z) :
    (∑ i, (head758 (Z^2*s.p i) - head758 (Z^2*s.q i))) =
    Z^2 * ((∑ i, (head758 (s.p i) - head758 (s.q i))) + s.r * log Z) := by
  rw [Spacing.Data.r,sum_mul,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [scale758 (pow_pos hz 2) (ends806 s i).1,scale758 (pow_pos hz 2) (ends806 s i).2.1,
    ← (ends806 s i).2.2,log_pow]
  push_cast
  ring

theorem physical806 {y H b : ℝ} (hy : 0 < y) (hb : 0 ≤ b)
    (hH : b ≤ 2*H) (hr : 4*b ≤ y) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ {h : ℕ}, (h : ℝ) ≤ b → ∀ (s : Spacing.Data (h+1))
      {u : ℝ} (hu : 0 < u), let t := stretch805 s hu
      ∃ G K L U : Matrix (Fin (h+1)) (Fin (h+1)) ℝ,
        t.admissible G K L U ∧ t.quad G K ∧ ∀ V : ℝ,
        (∑ i, (head758 (Z^2*t.p i) - head758 (Z^2*t.q i))) +
          ((t.r * V + G.trace)/2 - Z^2*t.cost L U) ≤
        Z^2*u * (interaction802 s + s.r/2 * log (y^2 + jointConstant*H*y) +
          s.r * (1 + V - y^2)/(2*Z^2)) := by
  obtain ⟨Z,hz,he⟩ := uniform803 hy hb hH hr
  refine ⟨Z,hz,?_⟩
  intro h hh s u hu t
  obtain ⟨G,K,L,U,ha,hq,hc⟩ := he hh t
  refine ⟨G,K,L,U,ha,hq,fun V => ?_⟩
  have hv := mul_le_mul_of_nonneg_left (hc V) (sq_nonneg Z)
  have h₁ : interaction802 t = u * interaction802 s := interaction805 s hu
  have h₂ : t.r = u * s.r := size805 s hu
  rw [h₁,h₂] at hv
  rw [heads806 t hz,h₂]
  field_simp at hv ⊢
  linarith only [hv]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ends806
#print axioms Erdos366.Skeleton.Neutral.heads806
#print axioms Erdos366.Skeleton.Neutral.physical806
