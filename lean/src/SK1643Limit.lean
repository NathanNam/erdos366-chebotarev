import SK229Cold
import OAI.NumberTheory.Beal.WindowPrice.Recession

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
open scoped BigOperators NumberField
set_option maxHeartbeats 760000
set_option maxRecDepth 9500
omit [IsGalois ℚ E]

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

theorem readStrip1643 {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (t : Test E A) :
    t.strip.read Z ≤ t.read Z := by
  induction t using Test.induct2 with
  | zero => simp
  | tap => simp
  | win w D h =>
    have pos : 0 ≤ w.slope v κ := (Z.val_glob w.ne).nonneg
    simp only [Test.win,Test.strip_run,Cmd.strip,Test.read_run,Cmd.read,
      Win.slope_one (Win.strip_d w)]
    exact w.read_mono Z le_rfl pos
  | add _ _ ha hb =>
    rw [map_add,Test.read_add,Test.read_add]
    exact sup_le_sup ha hb

omit [Nonempty X] [Finite X] in
theorem premium1643 (v : FinPlace E) (t : Test E A) (κ : ℝ) :
    t.premium v κ = κ * t.premium v 1 := by
  induction t using Test.induct2 with
  | zero => simp
  | tap => simp
  | win w D h => simp only [Test.win,Test.premium_run,Cmd.premium,Win.slope]; ring
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,mul_add]

theorem thermal1643 (sys : WindowPrice.System E) (v : FinPlace E) (t : Test E A) :
    Tendsto (fun κ : ℝ => (sys.W v κ).cost t) (𝓝[>] 0) (𝓝 (sys.C.cost t)) := by
  have scale : Tendsto (fun κ : ℝ => κ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have lo : Tendsto (fun κ : ℝ => sys.C.cost t - κ * (t.strip.fee / v.place.weight))
      (𝓝[>] 0) (𝓝 (sys.C.cost t)) := by
    simpa only [zero_mul,sub_zero] using
      (tendsto_const_nhds (x := sys.C.cost t)).sub (scale.mul_const (t.strip.fee / v.place.weight))
  have hi : Tendsto (fun κ : ℝ => sys.C.cost t + κ * t.premium v 1)
      (𝓝[>] 0) (𝓝 (sys.C.cost t)) := by
    simpa only [zero_mul,add_zero] using
      (tendsto_const_nhds (x := sys.C.cost t)).add (scale.mul_const (t.premium v 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with κ hk
    have h := sys.pf_single v hk t.pure_strip
    rw [sys.C_strip] at h
    exact (sub_le_comm.mp h).trans ((sys.W_transfer v hk).cost_le (fun Z => readStrip1643 Z t))
  · filter_upwards [self_mem_nhdsWithin] with κ hk
    exact (sys.dom_premium v hk t).trans_eq (congrArg (sys.C.cost t + ·) (premium1643 v t κ))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.readStrip1643
#print axioms Erdos366.Skeleton.Neutral.premium1643
#print axioms Erdos366.Skeleton.Neutral.thermal1643
