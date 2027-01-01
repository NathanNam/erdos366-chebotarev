import SK187ShiftTaps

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


open WindowPrice

variable {C : Type} [Fintype C]
  (r : Readings E C G) (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)

/-- The cost of starting the coordinate taps at arbitrary depths,
keeping the common background, prefixes and markers unchanged. -/
def floorCost203 (z : Fin r.A → ℝ) : ℝ :=
  sys.C.cost (Calibration.base {r with floor := z} pr l) / normalizer r

omit [IsGalois ℚ E] in
theorem mono203 : Monotone (floorCost203 r sys pr l) := by
  intro u v huv
  have hn : 0 < normalizer r :=
    mul_pos (mul_pos (Nat.cast_pos.mpr r.many) (batch_pos G)) r.out.mass_pos
  unfold floorCost203
  refine div_le_div_of_nonneg_right (sys.C_transfer.cost_le ?_) hn.le
  intro Z
  simp only [Calibration.base,Test.read_add]
  refine sup_le_sup le_rfl ?_
  simp only [ground,Test.read_sum,Test.read_tap]
  refine Finset.sup_mono_fun fun a _ => Finset.sup_mono_fun fun b _ =>
    Finset.sup_mono_fun fun c _ => ?_
  exact Tap.read_mono Z _ (huv a)

omit [IsGalois ℚ E] in
theorem translate203 (u : ℝ) :
    floorCost203 r sys pr l (fun i => r.floor i + u) = shiftCost187 r sys pr l u := by
  change sys.C.cost (Calibration.base (shiftObs187 r u) pr l) / normalizer r = _
  rw [shiftBase187]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.floorCost203
#print axioms Erdos366.Skeleton.Neutral.mono203
#print axioms Erdos366.Skeleton.Neutral.translate203
