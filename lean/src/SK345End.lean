import SK345Make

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
set_option maxHeartbeats 2700000
variable {M k r j m a z : ℕ} {I J : Type} [Fintype I] [Fintype J]
    {T : Slots E M} {C B H V η : ℝ} {Y : ℕ → ℝ} {X : ℝ}
    (W : Batch T I J (copies r))

variable (hk : 0 < k) (hr : 0 < r) (hP : 1 ≤ Fintype.card (Incoming I J k))
  (hY : ∀ l, 192 ≤ Y l) (F : ∀ l, layout345 W hk (Y l) x y n)

theorem residue345
    (hn : 0 < n) (hz : 1 ≤ z) (ht : copies r ≤ z*n)
    (ha : Fintype.card I + Fintype.card J ≤ a * Module.finrank ℚ E * j * (n+1))
    (h : NullPairs T) (hy : Tendsto Y atTop atTop)
    (hb : 0 ≤ B) (hs : ∀ {L : Type} [Fintype L] (b : L → Bits E),
      grid.value (stack b) ≤ B * (Fintype.card L:ℝ)^2) :
    Under (fun l => residue (seq345 W hk hr hP hY F l).build.data
        (Module.finrank ℚ E) (fieldDisc E))
      (residueRate ((6*(a:ℝ))*(B*(2*(z:ℝ))^2)) j k n) (cubic E n) := by
  have hu : 1 ≤ 2*(z:ℝ) := by exact_mod_cast (show 1 ≤ 2*z by omega)
  have hc : (↑(2*copies r):ℝ) ≤ 2*(z:ℝ)*n := by
    exact_mod_cast (show 2*copies r ≤ 2*z*n by rw [mul_assoc]; exact Nat.mul_le_mul_left _ ht)
  refine into_residue h (seq345 W hk hr hP hY F) hy hY
    (fun l => (Batch.mesh_spec T (hY l)).1) (fun l => (Batch.mesh_spec T (hY l)).2.1)
    (fun s => W.site s.1) (fun s => pull343 (W.job s.1) (anchor343 T)) (fun s => s.2)
    (fun s => W.site_label s.1) ?_ (fun _ _ => rfl) hb hs hn hk (scalar_count hk ha) hu hc
  exact fun l s => (Batch.mesh_spec T (hY l)).2.2 _ (W.site_label s.1)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.residue345
