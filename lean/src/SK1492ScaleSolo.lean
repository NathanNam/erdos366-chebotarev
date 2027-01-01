import SK1492Goals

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


open WindowPrice Erdos366.PacketCosts Finset
open scoped BigOperators
attribute [local instance] Cone.costs
set_option maxHeartbeats 5600000
set_option maxRecDepth 34000
variable {K X : Type} [Field K] [NumberField K] {A : Env X}
  (g : Factor) {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

omit [NumberField K] in
theorem scTap1492 (a : Tap K A) (h : ℝ) :
    rescale1492 g (Test.tap a h) = Test.tap a (g.val * h) := by
  simp [rescale1492, Test.tap, Test.run]

omit [NumberField K] in
theorem scWin1492 (w : Win K A) (D : Band) (h : ℝ) :
    rescale1492 g (Test.win w D h) =
      Test.win w (D.scale g.val⁻¹ (inv_pos.mpr g.property)) (g.val * h) := by
  simp [rescale1492, rev1492, Test.win, Test.run]

omit [NumberField K] in
theorem scPull1492 (t : Test K A) {Y : Type} {B : Env Y} {f : Y → X} (hf : B.Local A f) :
    rescale1492 g (t.pull hf) = (rescale1492 g t).pull hf := by
  induction t using Test.induct2 with
  | zero => simp
  | tap a h =>
    rw [scTap1492,Test.tap,Test.pull_run,Cmd.pull]
    exact scTap1492 g (a.pull hf) h
  | win w D h =>
    rw [scWin1492,Test.win,Test.pull_run,Cmd.pull]
    exact scWin1492 g (w.pull hf) D h
  | add t u ht hu => rw [map_add,map_add,ht,hu,map_add,map_add]

omit [NumberField K] in
theorem scOne1492 (t : Test K A) : rescale1492 1 t = t := by
  induction t using Test.induct2 with
  | zero => simp
  | tap a h => rw [scTap1492]; simp
  | win w D h => rw [scWin1492]; simp
  | add t u ht hu => rw [map_add,ht,hu]

variable [Finite X] [Nonempty X]

theorem scSolo1492 (t : Test K A) (ht : t.Literal) :
    ∃ (D : Type) (_ : Fintype D) (q : TapList X) (W : D → Win K A)
      (B : D → Band) (H : D → ℝ),
      ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (g : Factor),
      (rescale1492 g t).read L =
        (q.scale g.val).read L.series A ⊔
          (rescale1492 g (∑ i, Test.win (W i) (B i) (H i))).read L := by
  induction t using Test.induct2 with
  | zero =>
    exact ⟨Empty,inferInstance,0,Empty.elim,Empty.elim,Empty.elim,by simp⟩
  | tap a h =>
    obtain ⟨hm,hj⟩ := ht a h (by simp [Test.tap,Test.run])
    have : NeZero a.m := ⟨hm⟩
    refine ⟨Empty,inferInstance,TapList.ask (fun x => modO a.m (a.x x)) h,
      Empty.elim,Empty.elim,Empty.elim,?_⟩
    intro v κ L g
    rw [scTap1492]
    simp [Tap.read,Read.tapMod_ne_zero,hj]
    exact Probe.read_tap (.of_forall fun _ => a.typed.post (modO _)) _
  | win w D h =>
    exact ⟨Unit,inferInstance,0,fun _ => w,fun _ => D,fun _ => h,by simp⟩
  | add t u ht' hu' =>
    obtain ⟨D,_,q,W,B,H,hq⟩ := ht' (fun a h ha => ht a h (by simp [ha]))
    obtain ⟨D',_,r,W',B',H',hr⟩ := hu' (fun a h ha => ht a h (by simp [ha]))
    refine ⟨D ⊕ D',inferInstance,q+r,Sum.elim W W',Sum.elim B B',Sum.elim H H',?_⟩
    intro v κ L g
    rw [Fintype.sum_sum_type,map_add,map_add,map_add,Test.read_add,Test.read_add,
      hq,hr,TapList.read_add]
    exact sup_sup_sup_comm ..


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scTap1492
#print axioms Erdos366.Skeleton.Neutral.scWin1492
#print axioms Erdos366.Skeleton.Neutral.scPull1492
#print axioms Erdos366.Skeleton.Neutral.scOne1492
#print axioms Erdos366.Skeleton.Neutral.scSolo1492
