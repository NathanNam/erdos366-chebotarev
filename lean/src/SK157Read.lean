import SK157Rows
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
set_option maxHeartbeats 6500000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {G : ℕ} {C I J : Type}
  [Fintype C] [Fintype I] [Fintype J] (R : Readings E C G)
  {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)

/-- Each extension tap can be reconstructed with the same depth and sector.
The argument concerns observations, before any price is assigned. -/
theorem extension_read_le (M : Matrix I C (𝓞 E)) (h : I → ℝ)
    (N : Matrix J C (𝓞 E)) (t : J → ℝ)
    (hr : ∀ j, atDepth M h (N j) (t j)) :
    (extension R N t).read Z ≤ (extension R M h).read Z := by
  refine Read.le_iff.mpr fun W x hx => ?_
  rw [seesExtension] at hx ⊢
  refine ⟨hx.1,fun u z j => ?_⟩
  obtain ⟨n,idx,a,hd,hm⟩ := hr j
  simp only [signal_combination R u z M idx a _ hm]
  refine World.hasTapMod_pointwise_sum
    (x := fun k i w => a k * signal R u z (M (idx k)) (x i w)) ?_
  intro k _
  have hk := (hx.2 u z (idx k)).mul_left (a k)
  rw [hd k] at hk
  exact hk

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extension_read_le
