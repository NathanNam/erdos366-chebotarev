import SK199Arch
import SK199ArchDelta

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


open Global366.GainLink.Packet Erdos366.DMap

/-- Account for the scalar approximation, both independent short
rows and the entire degree-n expansion at a single frequency. -/
theorem sizeArch199 (hn : 0 < n) (he : Even n) (τ : E →ₐ[ℚ] ℂ)
    (i l : Fin (n+1)) {z a b c w : E} {s η ε : ℝ} (hs : 0 < s) (_hε : 0 < ε)
    (heps : (n:ℝ)*ε < η/2) (hlog : (n:ℝ)*Real.log 2 ≤ s*(η/4))
    (hz : ‖τ z‖ ≤ Real.exp (s*(-(R (offsetOrder E n)/(Module.finrank ℚ E:ℝ))+η/4)))
    (ha : ‖τ a‖ ≤ Real.exp (s*(-(2:ℝ)/3+ε)))
    (hb : ‖τ b‖ ≤ Real.exp (s*(-(2:ℝ)/3+ε)))
    (hc : ‖τ c‖ ≤ Real.exp (s*(-(2:ℝ)/3+ε)))
    (hw : ‖τ w‖ ≤ Real.exp (s*(-(2:ℝ)/3+ε))) :
    ‖τ (z * SymStep.entry n i.val l.val a b c w)‖ ≤
      Real.exp (s*(-ShortRows.delta d none+η)) := by
  refine (scalarArch199 τ i l hz ha hb hc hw).trans (Real.exp_le_exp.mpr ?_)
  rw [deltaSplit199 d hn he,markDelta199 E]
  linarith only [mul_lt_mul_of_pos_left heps hs,hlog]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sizeArch199
