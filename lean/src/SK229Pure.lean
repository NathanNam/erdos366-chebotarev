import SK228Taps
import SK174Capacity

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
open scoped BigOperators
variable {C D : Type} [Fintype C] [Fintype D] (p : Plan d G) (j : C → Alphabet d)
  (pr : Finset Nat.Primes) (l : ℕ) (r : Readings E C G)
omit [IsGalois ℚ E]

/-- Both lists of projected markers remain pure on every packet restriction. -/
theorem markersPure229 : (restrictTo d p j).markers.Pure := by
  simp only [restrictTo, project, windows, map_add, map_sum,
    Test.Pure, Test.all_sum, Test.all_add]
  intro i _ c _
  constructor <;> intro z _ k _ <;>
    erw [Test.win, Test.pull_run, Cmd.pull] <;>
    exact (Test.all_win _ _ _ _).mpr ⟨rfl,rfl⟩

/-- The same prior can be kept throughout the row changes. -/
theorem pure229 : (prior228 (restrictTo d p j) pr l).Pure := by
  unfold prior228
  refine (Test.all_add _ _ _).mpr ⟨(Test.all_add _ _ _).mpr
    ⟨(backgroundTaps89 d p j).pure, markersPure229 d p j⟩, ?_⟩
  simp only [prefixes, Test.all_sum, Test.all_tap, implies_true]

theorem tensorPure229 (M : Matrix D C (𝓞 E)) (u : Fin r.A × D → ℝ) :
    (tensor228 r M u).Pure := by
  simp only [tensor228, Test.Pure, Test.all_sum, Test.all_tap, implies_true]

omit [NumberField E] in
/-- Any submultiset of pure requests is pure, including the intermediate
lists that keep just some of the rows or some of the batch coordinates. -/
theorem pureSub229 {Ω : Type} {A : Env Ω} {R T : Test E A}
    (ht : T.Pure) (hle : R ≤ T) : R.Pure := by
  obtain ⟨U,rfl⟩ := exists_add_of_le hle
  exact ((Test.all_add _ _ _).mp ht).1

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.markersPure229
#print axioms Erdos366.Skeleton.Neutral.pure229
#print axioms Erdos366.Skeleton.Neutral.tensorPure229
#print axioms Erdos366.Skeleton.Neutral.pureSub229
