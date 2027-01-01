import SK144Mixed
import OAI.NumberTheory.Beal.WindowPrice.Price

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone Erdos366.LeafScale
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n) (p : Plan d G)

omit [NumberField E] in
theorem pull_twice {A B C : Type} {X : Env A} {Y : Env B} {Z : Env C}
    {f : A → B} {g : B → C} (hf : X.Local Y f) (hg : Y.Local Z g)
    (t : WindowPrice.Test E Z) :
    (t.pull hg).pull hf = t.pull (hg.comp hf) := by
  induction t using WindowPrice.Test.induct with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | run c h => cases c <;> rw [WindowPrice.Test.pull_run, WindowPrice.Test.pull_run,
      WindowPrice.Test.pull_run] <;> rfl

variable {C : Type} [Fintype C]

def selectAssignment (j : C → Alphabet d) (w : Assign d p id) : Assign d p j :=
  fun i => w (i.1,j i.2)

theorem selectLocal (j : C → Alphabet d) :
    (context d p id).Local (context d p j) (selectAssignment d p j) :=
  fun _ _ _ h i => h (i.1,j i.2)

def oneBackground (i : Fin p.A) (c : Alphabet d) : WindowPrice.Test E (context d p id) :=
  project d p id i c (tapped d p i c)

theorem pull_background (j : C → Alphabet d) :
    WindowPrice.Test.pull (selectLocal d p j)
      (∑ i, ∑ c, project d p j i c (tapped d p i (j c))) =
    ∑ i, ∑ c, oneBackground d p i (j c) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact pull_twice (selectLocal d p j) (show
    (context d p j).Local (p.pkt i (j c)).env (fun w => w (i,c)) from
    fun _ _ _ he => he (i,c)) (tapped d p i (j c))

theorem background_split : (XZ d p).background =
    (first d p).background.pull (takeFirst_local d p) +
      (spare d p).background.pull (takeSpare_local d p) := by
  let j : Current d → Alphabet d := fun c => .inr (.inr c)
  refine Eq.trans ?_ (congrArg₂ (· + ·)
    (pull_background d p (onX d)).symm (pull_background d p j).symm)
  change (∑ i, ∑ c, oneBackground d p i c) =
    (∑ i, ∑ c, oneBackground d p i (onX d c)) + (∑ i, ∑ c, oneBackground d p i (j c))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Alphabet, Letters, Tail, Current, Fintype.sum_sum_type]
  rw [← add_assoc]
  rfl

variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) [Z.WindowLaws]

theorem price_pair (X : WindowPrice.Test E (first d p).env)
    (Y : WindowPrice.Test E (spare d p).env) :
    Z.testPrice.cost (X.pull (takeFirst_local d p) + Y.pull (takeSpare_local d p)) =
      Z.testPrice.cost X + Z.testPrice.cost Y := by
  let T := X.pull (Env.local_fst (B := (spare d p).env)) + Y.pull Env.local_snd
  have ht : T.pull (iso_env d p).symm.local =
      X.pull (takeFirst_local d p) + Y.pull (takeSpare_local d p) := by
    unfold T
    rw [map_add, pull_twice, pull_twice]
    rfl
  rw [← ht]
  calc
    _ = Z.testPrice.cost T := by
      reduce_test_cost Z
      rw [WindowPrice.Test.read_pull]
      exact Read.cost_comap (.of_forall fun _ => (iso_env d p).symm) _
    _ = _ := by
      unfold T
      reduce_test_cost Z
      rw [WindowPrice.Test.read_add, WindowPrice.Test.read_pull, WindowPrice.Test.read_pull]
      exact Read.cost_prod ..

theorem background_eq :
    Z.testPrice.cost (XZ d p).background =
      Z.testPrice.cost (first d p).background + Z.testPrice.cost (spare d p).background := by
  rw [background_split]
  exact price_pair d p Z _ _

theorem background_le :
    Z.testPrice.cost (XZ d p).background ≤
      Z.testPrice.cost (first d p).background + Z.testPrice.cost (spare d p).background :=
  (background_eq d p Z).le

end
end Erdos366.Skeleton.Neutral
