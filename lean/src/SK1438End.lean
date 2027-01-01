import SK1437End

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


open WindowPrice Profile Gauss ScaledModel MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    [L.WindowLaws] {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (w : Win K A) {P R : Band} {h s H : ℝ}

theorem strip1438 (hr : R ≤ P) (hp : 0 ≤ H) (hu : ∀ r ∈ P, h + s/r ≤ H) :
    (w.read L P h s).UB (w.read L R h s)
      (Asymptotic.const L.U (w.cut.J.mass * ((P.len - R.len) * H))) := by
  refine (Probe.read_ub w.glob_typed _ _).weaken ?_
  have b (I : Band) (x y : ℝ) : Integrable (I.lid 0 x y) logHaar := by
    simpa using (I.window_lid 0 x y).logIntegrable
  have hi : Integrable (fun r => max (P.lid 0 h s r - R.lid 0 h s r) 0) logHaar :=
    ((b P h s).sub (b R h s)).sup (integrable_zero ..)
  rw [L.view_defect (P.window_lid ..).toRadial (R.window_lid ..).toRadial hi,
    Shape.card_id,Nat.cast_one,one_mul,Asymptotic.const_le]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  have hint (I : Band) : ∫ r, I.lid 0 H 0 r ∂logHaar = I.len * H := by
    simpa using I.integral_lid 0 H 0 (by intro r _; simpa using hp)
  rw [sub_mul,← hint P,← hint R,← integral_sub (b P H 0) (b R H 0)]
  refine integral_mono hi ((b P H 0).sub (b R H 0)) fun r => ?_
  change max (_ - _) 0 ≤ P.lid 0 H 0 r - R.lid 0 H 0 r
  by_cases hm : r ∈ R
  · simp [P.lid_of_mem _ _ _ (hr hm), R.lid_of_mem _ _ _ hm]
  rw [R.lid_of_notMem _ _ _ hm,R.lid_of_notMem _ _ _ hm,sub_zero,sub_zero]
  by_cases ht : r ∈ P
  · simp only [P.lid_of_mem _ _ _ ht,zero_div,add_zero,max_eq_right hp]
    exact max_le (max_le hp (hu r ht)) hp
  simp [P.lid_of_notMem _ _ _ ht]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.strip1438
