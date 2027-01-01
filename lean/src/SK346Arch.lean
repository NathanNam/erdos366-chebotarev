import SK344End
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
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Sink.Exterior Reflection
variable {M k j b : ℕ} {T : Slots E M} {X : ℝ}

theorem split346 (n j k : ℕ) (T : Slots E M) (hk : 0 < k)
    (hX : 192 ≤ X) (F : layout345 (fixedBatch T n j) hk X x y n) :
    let W := fixedBatch T n j
    archError (make345 W hk (dyad_bounds (2*n)).1 (enough T n j k) hX F).build.data (target E n) =
      W.coreCost n + ∑ c, Sink.Exterior.line W (Batch.meshAt T X hX) k X c := by
  intro W
  let D := Batch.meshAt T X hX
  change (∑ p, D.A (counts ((W.sheet hk).matrix X) p)) -
    (∑ v : Remaining (Supply T n j) (Move E n j) k, D.A (sorted343 T W v X)) - target E n = _
  have ha : (∑ v : Remaining (Supply T n j) (Move E n j) k, D.A (sorted343 T W v X)) =
      ∑ v, D.A (W.scalar k X v) := arch344 T n j k D.N X D.z
  rw [ha,(W.sheet hk).count]
  exact W.split_cost hk hX (Batch.mesh_spec T hX).2.2

theorem cost346 (hn : 0 < n) (he : Even n) (hj : 1 ≤ j) (hk : 0 < k)
    (hM : 385 ≤ (M:ℝ)) (hf : (fixes T).card ≤ b)
    (hX : 192 ≤ X) (F : layout345 (fixedBatch T n j) hk X x y n) :
    archError (make345 (fixedBatch T n j) hk (dyad_bounds (2*n)).1 (enough T n j k) hX F).build.data
      (target E n) ≤ archRate (rateWith b (Dsource/6) 5 4) j M n * cubic E n := by
  rw [split346]
  let W := fixedBatch T n j
  have h₁ := cost_bound T he hn hj
  have hu := legal T (Clock.all E n j) (dyad_bounds (2*n)).2.1 j
  have ht := (tree_linear hn (show 0 < 2 by decide) (le_refl (2*n))).1
  have h₂ := sum_line W hu hk hX hM (Batch.mesh_spec T hX).2.2 hf ht hn (small T n hj)
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold cubic; positivity)
  have hd : 0 ≤ Dsource := Dsource_eq.symm ▸ Spectral93.dplus_nonneg
  have hc : 0 ≤ Dsource/6 := by positivity
  have hq : 0 ≤ Sink.Exterior.charge b 4 * ((5:ℕ):ℝ) := by unfold Sink.Exterior.charge; positivity
  unfold Batch.coreRate archRate rateWith
  rw [mul_add (Dsource/6 + Sink.Exterior.charge b 4 * ((5:ℕ):ℝ)),add_comm (Dsource/6 * _)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) (by positivity))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hq) (sq_nonneg _))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.split346
#print axioms Erdos366.Skeleton.Neutral.cost346
