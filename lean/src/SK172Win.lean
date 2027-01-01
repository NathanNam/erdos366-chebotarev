import SK171Mean
import CM11Loaded

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Profile
open Erdos366.Action Erdos366.First Erdos366.Gate
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (I : Sector)
  {X : Type} [Finite X] [Nonempty X] {A : Env X}
  (x : X → 𝓞 E) (hx : A.Typed I x) (g : Gal(E/ℚ)) (B : Band) {H : ℝ} {N L m : ℕ}

private theorem bandLid (hκ : 0 < κ) (hH : 0 ≤ H) :
    (B.scale κ hκ).lid 0 H 0 = (fun r => 0 + Erdos366.Cells.depth B H (r/κ)) := by
  funext r
  by_cases h : r/κ ∈ B
  · rw [Band.lid_of_mem _ _ _ _ ((B.mem_scale κ hκ).mpr h),
      Erdos366.Cells.depth, Set.indicator_of_mem h, zero_div, add_zero, max_eq_right hH,
      zero_add]
  · rw [Band.lid_of_notMem _ _ _ _ (mt (B.mem_scale κ hκ).mp h),
      Erdos366.Cells.depth, Set.indicator_of_notMem h, zero_add]

/-- A marker on the physical band κB is supplied by the order-one arithmetic jet
on B. The finite alphabet gives one label identity for all assignments. -/
theorem windowFirst (hκ : 0 < κ) (hH : 0 ≤ H)
    (hn : 1 ≤ N) (hl : N ≤ L) (hm : L < m)
    (ht : B.hi * H ≤ Erdos366.Rho.top v.resPrime N L m) :
    (WindowPrice.Test.win (WindowPrice.Win.marker (A := A) I
        (fun z => RingOfIntegers.mapRingHom g.toRingHom (x z))
        (fun _ _ he => congrArg (RingOfIntegers.mapRingHom g.toRingHom) (hx he)))
      (B.scale κ hκ) H).read Z ≤
    (Erdos366.Rho.arithmetic Z I (Erdos366.SplitDigits.incl v) g 0 1 L m
      (Erdos366.Cells.depth B H)).read (fun _ z => modO (v.resPrime.val^L) (x z)) := by
  let f := RingOfIntegers.mapRingHom g.toRingHom
  let w := WindowPrice.Win.marker (A := A) I (fun z => f (x z))
    (fun _ _ he => congrArg f (hx he))
  have hadm : Erdos366.Sep.Admissible B (Erdos366.Rho.top v.resPrime N L m)
      (Erdos366.Cells.depth B H) := by
    refine ⟨Erdos366.Cells.depth_window B.isBand hH,
      .of_forall fun _ hz => Set.indicator_of_notMem hz _, .of_forall fun z hz => ?_⟩
    rw [Erdos366.Cells.depth, Set.indicator_of_mem hz]
    exact (mul_le_mul_of_nonneg_right hz.2.le hH).trans ht
  rw [WindowPrice.Test.read_win, WindowPrice.Win.slope_one (w := w) rfl]
  change ((Z.view (.full I) .id 0 ((B.scale κ hκ).lid 0 H 0)).read
    (fun i z => Z.glob i (f (x z))) : Read Z.series (fun _ => A)) ≤ _
  rw [ScaledModel.view_full, bandLid B hκ hH]
  refine Read.le_iff.mpr fun W u hu => ?_
  have tx (i : Z.ι) : A.Typed I (fun z => modO (v.resPrime.val^L) (x z)) :=
    fun _ _ he => congrArg _ (hx he)
  have ty (i : Z.ι) : A.Typed I (fun z => Z.glob i (f (x z))) :=
    fun _ _ he => congrArg _ (congrArg f (hx he))
  obtain ⟨ha,hP⟩ := (World.sees_read (.of_forall tx)).mp hu
  refine (World.sees_read (.of_forall ty)).mpr ⟨ha,?_⟩
  let G := branchOf (v := v) (Erdos366.SplitDigits.incl v) g
  obtain ⟨φ,hφ⟩ := (theorem_6_8.{0,0} Z).label G L
  refine ((theorem_6_8.{0,0} Z).first I (Erdos366.SplitDigits.incl v) g 0
    φ hφ hκ hn hl hm B.isBand hadm W _ ?_ _ ?_ ?_).mp hP
  · rw [up_zero]
    exact World.has_tap.mpr ⟨ha.typed (.of_forall tx),
      ha.zero.map (fun _ z => modO (v.resPrime.val^L) (x z))⟩
  · rw [up_zero]
    exact World.has_tap.mpr ⟨ha.typed (.of_forall ty),ha.zero.map (fun i z => Z.glob i (f (x z)))⟩
  · have hj := eventually_all.mpr (fun z : X => label_event hφ (x z))
    filter_upwards [hj] with i hi
    intro t
    rw [hi (u i t)]
    exact congrArg _ (Erdos366.SplitDigits.actual Z g (x (u i t)) i).symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.windowFirst
