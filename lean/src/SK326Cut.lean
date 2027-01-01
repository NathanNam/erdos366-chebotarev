import SK319End
import PadSupplyPacket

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


open Global366.SymStep Global366.RealLocal Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Station
open Finset
set_option maxHeartbeats 7500000
variable {M k r j m a z : ℕ} {I J : Type} [Fintype I] [Fintype J]
    {T : Slots E M} {C B H V η : ℝ} {Y : ℕ → ℝ}
    (W : Batch T I J (copies r))

theorem cutoff326 (hk : 0 < k) (hr : 0 < r) (hP : 1 ≤ Fintype.card (Incoming I J k))
    (hY : ∀ l, 192 ≤ Y l) (F : ∀ l, W.Layout hk (Y l) x y n)
    (hn : 0 < n) (hz : 1 ≤ z) (ht : copies r ≤ z*n)
    (ha : Fintype.card I + Fintype.card J ≤ a * Module.finrank ℚ E * j * (n+1))
    (hu : NullPairs T) (hy : Tendsto Y atTop atTop)
    (hb : 0 ≤ B) (hs : ∀ {L : Type} [Fintype L] (b : L → Bits E),
      grid.value (stack b) ≤ B * (Fintype.card L:ℝ)^2)
    (hV : 0 ≤ V) (hv : ∀ b : Bits E, grid.value (bit b.val) ≤ V * Module.finrank ℚ E)
    (approx : ∀ N : ℕ, ∃ l ≥ N, Approximable (W.sequence hk hr hP hY F l) H m)
    (arch : Under (fun l => archError (W.sequence hk hr hP hY F l).build.data (target E n))
      (archRate C j M n) (cubic E n))
    (hη : 0 < η) :
    ∀ N : ℕ, ∃ l ≥ N, Component.Splice.Cross.Tail.AtCost (W.sequence hk hr hP hY F l)
      C ((6*(a:ℝ))*(B*(2*(z:ℝ))^2)) (curve (14*k*a*Module.finrank ℚ E*j) z V)
      ((↑(14*k*a*Module.finrank ℚ E*j):ℝ) * (↑(6113*z):ℝ)) H m j M k η := by
  let D := W.sequence hk hr hP hY F
  let U := W.sheet hk
  have hl := U.actual_limit D Y hu hy hY (fun l i =>
    (Batch.mesh_spec T (hY l)).2.2 _ (W.start_label i)) (fun _ => rfl) (fun _ => rfl)
  simp only [Station.Sheet.limit,← Finset.mul_sum] at hl
  have hpos : 0 < cubic E n := by
    have hf : 0 < Module.finrank ℚ E := Module.finrank_pos
    unfold cubic
    positivity
  have hp := linear_count hk hn ha
  have hlim := limiting_bound E hn hp ht hV (fun i => grid.value (bit (U.s i).val))
    (fun i => hv (U.s i))
  have hc := eventually_below hl hlim hpos (show 0 < η/4 by positivity)
  have hq : Fintype.card (Leaves r (tailDepth r)) ≤ 6113*z*n :=
    (tree_small hr).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ ht)
  exact common_cutoff D hη hp hq
    (Eventually.of_forall (fun l => (Batch.mesh_spec T (hY l)).1.ge))
    approx hc (W.residue_bound hk hr hP hY F hn hz ht ha hu hy hb hs) arch

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cutoff326
