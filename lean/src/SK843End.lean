import SK841End
import SK837End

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


open Finset Erdos366.Register
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000
variable {I : Type} [Fintype I] (B : I → Band) (N : I → Prop) (κ : ℝ)

def oriented843 (i : I) : ℝ × ℝ :=
  if N i then (-(κ/(B i).lo),-(κ/(B i).hi)) else endpoints837 κ (B i)

def fee843 :=
  ((∑ i, rawOne (endpoints837 κ (B i))) -
    (∑ i, ∑ j, if i = j then 0 else rawBetween (oriented843 B N κ i) (oriented843 B N κ j))/2)/2

def mass843 := ∑ i, (κ / (B i).lo - κ / (B i).hi)

theorem exact843 {k : ℕ} (s : Spacing.Data k) (σ : I ≃ Fin k)
    (hp : ∀ i, s.p (σ i) = κ / (B i).lo)
    (hq : ∀ i, s.q (σ i) = κ / (B i).hi)
    (hn : ∀ i, s.b (σ i) < 0 ↔ N i) :
    s.r = mass843 B κ ∧ interaction802 s = fee843 B N κ := by
  have he (i) : interval802 s (σ i) = oriented843 B N κ i := by
    unfold interval802 oriented843 endpoints837
    rw [← hp i,← hq i]
    simp only [Spacing.Data.p,Spacing.Data.q,hn i]
    split
    · simp
    rfl
  have h₁ : (∑ i, rawOne (s.q i,s.p i)) = ∑ i, rawOne (endpoints837 κ (B i)) := by
    rw [← σ.sum_comp (fun i => rawOne (s.q i,s.p i))]
    simp only [hp,hq,endpoints837]
  have h₂ : (∑ i, ∑ j, if i = j then 0 else rawBetween (interval802 s i) (interval802 s j)) =
      ∑ i, ∑ j, if i = j then 0 else rawBetween (oriented843 B N κ i) (oriented843 B N κ j) := by
    rw [← σ.sum_comp (fun i => ∑ j, if i = j then 0 else rawBetween (interval802 s i) (interval802 s j))]
    refine sum_congr rfl fun i _ => ?_
    rw [← σ.sum_comp (fun j => if σ i = j then 0 else rawBetween (interval802 s (σ i)) (interval802 s j))]
    simp only [he,σ.injective.eq_iff]
  constructor
  · rw [Spacing.Data.r,mass843,← σ.sum_comp s.m]
    refine sum_congr rfl fun i _ => ?_
    rw [← hp,← hq,Spacing.Data.p,Spacing.Data.q,Spacing.Data.m]
    split <;> ring
  rw [interaction802,h₁,h₂,fee843]

theorem lists843 (hk : 0 < κ) {k : ℕ} (hc : Fintype.card I = k)
    (hd : ∀ i j, i ≠ j → (N i ↔ N j) → (B i).hi ≤ (B j).lo ∨ (B j).hi ≤ (B i).lo) :
    ∃ (s : Spacing.Data k) (σ : I ≃ Fin k),
      (∀ i, s.p (σ i) = κ / (B i).lo) ∧ (∀ i, s.q (σ i) = κ / (B i).hi) ∧
      (∀ i, s.b (σ i) < 0 ↔ N i) := by
  refine signed841 hc _ _ N (fun i => div_pos hk (B i).hi_pos)
    (fun i => div_lt_div_of_pos_left hk (B i).pos (B i).lt) ?_
  intro i j hij hn
  exact (hd i j hij hn).symm.imp
    (fun e => div_le_div_of_nonneg_left hk.le (B j).hi_pos e)
    (fun e => div_le_div_of_nonneg_left hk.le (B i).hi_pos e)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oriented843
#print axioms Erdos366.Skeleton.Neutral.fee843
#print axioms Erdos366.Skeleton.Neutral.mass843
#print axioms Erdos366.Skeleton.Neutral.exact843
#print axioms Erdos366.Skeleton.Neutral.lists843
