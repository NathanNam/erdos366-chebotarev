import SK148Project

/-! The reduced first-factor tests are dominated by their XZ counterparts.
All equalities here are on the given assignment environments. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G)
variable (Z : ScaledModel v.val a.κ₀)

theorem scaledOwn (m : ℝ) (hG : 0 < G) (α : Fin a.A) (i : ↥d.positiveMass) :
    (own d a α i ((G:ℝ)^300)).scale (m/(G:ℝ)^300) = own d a α i m := by
  have hh : m / (G:ℝ)^300 * (G:ℝ)^300 = m := div_mul_cancel₀ _ (by positivity)
  unfold own project
  dsimp only
  erw [← WindowPrice.Test.pull_scale]
  unfold windows
  simp only [map_sum, WindowPrice.Test.win, WindowPrice.Test.scale_run, hh]
  rfl

omit [NumberField E] in
theorem scaleDouble {X A B : Type} {env : Env X} [Fintype A] [Fintype B]
    (g : ℝ) (f : A → B → WindowPrice.Test E env) :
    (∑ i, ∑ j, f i j).scale g = ∑ i, ∑ j, (f i j).scale g := by
  simp only [map_sum]

theorem scaledOwnBound (m : ℝ) (hG : 0 < G) (α : Fin a.A) (i : ↥d.positiveMass) :
    (own d a α i m).read Z ≤ ((first d a).markers.scale (m/(G:ℝ)^300)).read Z := by
  rw [← scaledOwn d a m hG α i]
  refine Read.le_iff.mpr fun W u hu => ?_
  change W.Sees (((∑ j, ∑ c, project d a (onX d) j c
    (oneWindow d a j (onX d c)) : WindowPrice.Test E (first d a).env).scale
    (m/(G:ℝ)^300)).read Z) u at hu
  erw [scaleDouble,seesMatrix d p v a Z] at hu
  have he := hu.2 α (.inl (.inl i))
  erw [oneWindow,map_add,map_add,WindowPrice.Test.read_add,World.sees_sup] at he
  exact he.1

theorem scaledFirstToXZ (s t : ℝ) :
    (((first d a).background.scale s + (first d a).markers.scale t).read Z).comap
        (fun _ => takeFirst d a) ≤
      ((XZ d a).background.scale s + (XZ d a).markers.scale t).read Z := by
  rw [background_split,splitWindows,map_add,map_add,
    ← WindowPrice.Test.pull_scale,← WindowPrice.Test.pull_scale,
    ← WindowPrice.Test.pull_scale,← WindowPrice.Test.pull_scale]
  simp only [WindowPrice.Test.read_add,WindowPrice.Test.read_pull]
  rw [Read.comap_sup (.of_forall fun _ => takeFirst_local d a)]
  exact sup_le_sup le_sup_left le_sup_left

end
end Erdos366.Skeleton.Neutral
open Erdos366.Skeleton.Neutral
#print axioms scaledOwn
#print axioms scaleDouble
#print axioms scaledOwnBound
#print axioms scaledFirstToXZ
