import SK171Run
import SK148Project
import SK148Cap
import AB20Local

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
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
  (v : FinPlace E) (Z : ScaledModel v a.κ₀)

omit [IsGalois ℚ E] in
theorem ownScale211 (α : Fin a.A) (i : ↥d.positiveMass) (T z : ℝ) :
    (own d a α i T).scale z = own d a α i (z*T) := by
  simp only [own,project]
  erw [← Test.pull_scale]
  apply congrArg
  simp only [windows,map_sum,Test.win,Test.scale_run]

omit [IsGalois ℚ E] in
/-- Extract the scaled current observations of all active letters.
Extra marker terms in the actual test remain on the larger side. -/
theorem scaledMarkers211 (z : ℝ) :
    (currentOnly d a (z * (G:ℝ)^300)).read Z ≤
      ((first d a).markers.scale z).read Z := by
  let w : PPlace E v.resPrime.val := ⟨v,rfl⟩
  refine Read.le_iff.mpr fun W u hu => ?_
  change W.Sees (((∑ i, ∑ c, project d a (onX d) i c
    (oneWindow d a i (onX d c))).scale z).read Z) u at hu
  simp only [map_sum] at hu
  unfold currentOnly
  erw [seesMatrix d v.resPrime w a Z] at hu ⊢
  refine ⟨hu.1, fun i j => ?_⟩
  have he := hu.2 i (.inl (.inl j))
  erw [oneWindow,map_add,map_add,Test.read_add,World.sees_sup] at he
  rw [← ownScale211]
  exact he.1

/-- The multi-marker background required by the primed clause of 7.4
is present in the scaled plain test at the exact scaled top. -/
theorem scaledBase211 (z : ℝ) :
    ((first d a).background.scale z + currentOnly d a (z * (G:ℝ)^300)).read Z ≤
      ((plain d b t U a l).scale z).read Z := by
  simp only [plain,zeroTest,base,map_add,Test.read_add]
  exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left
    (sup_le_sup_left (scaledMarkers211 d a v Z z) _)))

omit [IsGalois ℚ E] in
theorem primed211 (α : Fin a.A) (k : Fin (batch G)) (c : Current d) :
    (literal (first d a) α k (fun j => if c = j then 1 else 0)).x =
      primedValue d k (first d a) α c := by
  apply signalUnit (first d a) α k c
  intro j
  by_cases h : c = j
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h]

open OAI.NumberTheory.Beal.Profile
open Erdos366.Rho


/-- A supplied run can be read at any lower order and height on a
sub-band, with no change of the precision or the root index. -/
theorem restrictJet211 (r : LiveRun d) {B : Set ℝ} (hb : IsBand B)
    (hs : B ⊆ runBand d r) {H H' : ℝ} (hH : 0 ≤ H) (hle : H ≤ H')
    {q N prec root : ℕ} (hcount : q ≤ runOrder d r) (hN : 1 ≤ N)
    (hp : Fintype.card L + N - 1 ≤ prec) (hr : prec < root)
    (ht : d.mesh.z d.mesh.N * H' ≤ Erdos366.Rho.top v.resPrime N prec root) :
    arithmetic Z a.out (Erdos366.SplitDigits.incl v) r.val.1 0 q prec root (rise 0 H B) ≤
      arithmetic Z a.out (Erdos366.SplitDigits.incl v) r.val.1 0 (runOrder d r) prec root
        (rise 0 H' (runBand d r)) := by
  have hj : 1 ≤ runOrder d r := r.property.2
  have hL := hj.trans (runBound d r)
  have hband := isBand_Icc (runLeft d r) (d.mesh.z r.val.2.2.1)
  have ha := singleBand (runLeft d r) (hH.trans hle)
    ((mul_le_mul_of_nonneg_right (runRight d r) (hH.trans hle)).trans ht)
  have hsmall : rise 0 H B ≤ rise 0 H' (runBand d r) := by
    intro w
    by_cases hw : w ∈ B
    · rw [rise_of_mem _ _ hw,rise_of_mem _ _ (hs hw)]
      exact max_le_max le_rfl hle
    · rw [rise_of_notMem _ _ hw]
      unfold rise
      split
      · exact le_max_left _ _
      · exact le_rfl
  have ha' : Erdos366.Sep.Admissible (runBand d r) (top v.resPrime N prec root)
      (rise 0 H B) := by
    refine ⟨hb.window_rise _ _,.of_forall fun w hw =>
      rise_of_notMem _ _ (fun h => hw (hs h)),?_⟩
    filter_upwards [ha.2.2] with w hw
    intro h
    exact (mul_le_mul_of_nonneg_left (hsmall w) ((runLeft d r).le.trans h.1)).trans (hw h)
  refine (Erdos366.Scalar.smaller Z a.out (Erdos366.SplitDigits.incl v)
    prec root 0 r.val.1 a.pos hL hN (hcount.trans (runBound d r)) hp hr hband ha ha'
    hsmall).trans ?_
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : prec ≠ 0)
  exact Erdos366.Rho.literal_mono Z a.out (Erdos366.Action.branchOf (v := v)
    (Erdos366.SplitDigits.incl v) r.val.1) (up 0) a.pos hr hN hcount hband
      ha.1 ha.2.1 ha.2.2


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ownScale211
#print axioms Erdos366.Skeleton.Neutral.scaledMarkers211
#print axioms Erdos366.Skeleton.Neutral.scaledBase211
#print axioms Erdos366.Skeleton.Neutral.primed211
#print axioms Erdos366.Skeleton.Neutral.restrictJet211
