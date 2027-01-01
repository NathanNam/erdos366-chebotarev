import SK790End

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


open Finset Erdos366.Register Erdos366.A6
set_option maxHeartbeats 2500000
variable {h : ℕ} (s : Spacing.Data (h+1)) (d e : Fin h → ℝ)

theorem origin793 (hd : ∀ i, 0 ≤ d i) : StrictMono (z789 s d) ∧ ∀ i, 0 < z789 s d i := by
  have hm : StrictMono (z789 s d) := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    have hw : 0 < s.m i.succ := sub_pos.mpr (s.width _)
    linarith only [step789 s d i,hd i,hw]
  refine ⟨hm,fun i => lt_of_lt_of_le ?_ (hm.monotone (Fin.zero_le i))⟩
  rw [(ends789 s d).1]
  exact sub_pos.mpr (s.width _)

theorem gap793 (hd : ∀ i, 0 < d i) {i j : Fin (h+1)} (hij : i < j) :
    z789 s d i < z789 s d j - s.m j := by
  cases j using Fin.cases with
  | zero => exact False.elim ((Fin.not_lt_zero _) hij)
  | succ j =>
    rw [step789]
    exact ((origin793 s d (fun k => (hd k).le)).1.monotone
      (Fin.le_castSucc_iff.mpr hij)).trans_lt (lt_add_of_pos_right _ (hd j))

theorem residual793 (hd : ∀ i, 0 < d i) (he : ∀ i, e i ≤ d i) :
    Monotone (fun i => (spaced790 s d hd).b i - z789 s e i) := by
  refine Fin.monotone_iff_le_succ.mpr fun j => ?_
  simp only [spaced790,shift790,z789,padStep789,massStep789,Spacing.Data.m]
  linarith only [s.ordered j.castSucc j.succ rfl,he j]

theorem distance793 (hd : ∀ i, 0 < d i) (he : ∀ i, e i ≤ d i)
    {i j : Fin (h+1)} (hij : i < j) :
    z789 s e j - z789 s e i ≤ (spaced790 s d hd).b j - (spaced790 s d hd).b i := by
  linarith only [residual793 s d e hd he hij.le]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.origin793
#print axioms Erdos366.Skeleton.Neutral.gap793
#print axioms Erdos366.Skeleton.Neutral.residual793
#print axioms Erdos366.Skeleton.Neutral.distance793
