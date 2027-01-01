import SK390Sum
import SK388Mean
import SK259End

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


open Erdos366.PacketCosts OAI.NumberTheory.Beal.WindowPrice Finset
open OAI.NumberTheory.Beal.WindowPrice.Pool
variable {r c : ℝ}
variable {w v y : ℝ}

theorem bound390 (hw : 0 < w) (hv : 0 < v) (hr : 0 < r) (hlt : r < 1)
    (hy : 0 < y) (L : ℝ) (N : ℕ) (g : Factor) (a : ℝ)
    (h : ∀ α ε : ℝ, 0 < ε → a ≤ g.val*L * chain390 w v r y α (N+1) + ε) :
    a ≤ (∑ i, (g * factors388 hr N i).val) * (L * goal390 w v r y) +
      g.val * (L * terminal259 (w*r^(N+1)) (v*r^(N+1))) := by
  have hs : (∑ i, (g*factors388 hr N i).val) = g.val * ∑ i : Fin (N+1), r^i.val := by
    rw [Finset.mul_sum]
    rfl
  rw [hs]
  by_contra! ha
  obtain ⟨α,hα⟩ := fade259 (g.val*L) (w+v) (half_pos (sub_pos.mpr ha))
  have h₀ := h α _ (half_pos (sub_pos.mpr ha))
  rw [sum390 hw hv hr hlt hy] at h₀
  linarith only [ha,hα,h₀]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bound390
