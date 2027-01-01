import SK348Metric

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

theorem present348 (hk : 0 < k) (hr : 0 < r) (hP : 1 ≤ Fintype.card (Incoming I J k))
    (hY : ∀ l, 192 ≤ Y l) (F : ∀ l, layout345 W hk (Y l) x y n)
    (hn : 0 < n) (hz : 1 ≤ z) (ht : copies r ≤ z*n)
    (ha : Fintype.card I + Fintype.card J ≤ a * Module.finrank ℚ E * j * (n+1))
    (hu : NullPairs T) (hy : Tendsto Y atTop atTop)
    (hb : 0 ≤ B) (hs : ∀ {L : Type} [Fintype L] (b : L → Bits E),
      grid.value (stack b) ≤ B * (Fintype.card L:ℝ)^2)
    (hV : 0 ≤ V) (hv : ∀ b : Bits E, grid.value (bit b.val) ≤ V * Module.finrank ℚ E)
    (approx : ∀ N : ℕ, ∃ l ≥ N, fit348 (seq345 W hk hr hP hY F l) H m η)
    (arch : Under (fun l => archError (seq345 W hk hr hP hY F l).build.data (target E n))
      (archRate C j M n) (cubic E n))
    (hh : 1 ≤ H) (hη : 0 < η)
    (hg : growthCut ((↑(14*k*a*Module.finrank ℚ E*j):ℝ) * (↑(6113*z):ℝ))
        H m (η/2) ≤ (n:ℝ))
    (hsmall : Component.stage C ((6*(a:ℝ))*(B*(2*(z:ℝ))^2))
        (curve (14*k*a*Module.finrank ℚ E*j) z V) j M k n η ≤ 0.027165/6) :
    ∀ N : ℕ, ∃ l ≥ N,
      ∃ p : Presentation x y (Incoming I J k) (Remaining I J k)
        (Leaves r (tailDepth r)) n, p.Regular ∧ p.WithinBudget ∧
        p.scalar = (fun s => sorted343 T W s (Y l)) ∧ p.mesh = Batch.meshAt T (Y l) (hY l) := by
  intro N
  let D := seq345 W hk hr hP hY F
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
  have hrb := residue345 W hk hr hP hY F hn hz ht ha hu hy hb hs
  obtain ⟨v,hv'⟩ := eventually_atTop.mp (hc.and ((hrb η hη).and (arch η hη)))
  obtain ⟨l,hl,hfit⟩ := approx (max N v)
  obtain ⟨hd,hres,harch⟩ := hv' l ((le_max_right _ _).trans hl)
  have hm := leaf_mass (D l) (Batch.mesh_spec T (hY l)).1.ge hp hq
  have hfin := budget348 (D l) hn (by positivity) hh hη hg hfit hm hd hres harch hsmall
  exact ⟨l,(le_max_left _ _).trans hl,(D l).build,(D l).regular,hfin,rfl,rfl⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.present348
