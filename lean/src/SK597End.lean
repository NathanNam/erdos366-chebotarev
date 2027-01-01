import SK592End
import SK596End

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


open WindowPrice Finset
open scoped BigOperators
set_option maxHeartbeats 5600000
set_option maxRecDepth 23000
variable (p : Plan d G)
variable (s : Gal(E/ℚ) → Prop)
  (F : ↥d.positiveMass → L → Fin 2 → Band) (B : Fin 2 → Band)
  (hu : ∀ i (l : ↥(active596 d p i)), fiber596 d p i l.val =
    univ.image (label592 l.val s (F i l.val)))
  (he : ∀ i (l : ↥(active596 d p i)) j, expanded d l.val (F i l.val j) p.κ₀ p.pos G = B j)

abbrev cells597 := Σ i : ↥d.positiveMass, ↥(active596 d p i)
abbrev rows597 := Fin p.A × cells597 d p
abbrev batch597 := rows597 d p × Fin (batch G)

omit [IsGalois ℚ E] in
def window597 (z : Gal(E/ℚ) × batch597 d p) : Win E (Calibration.first d p).env :=
  win592 d p z.2.1.2.2.val (z.1,z.2.1.1,z.2.1.2.1,z.2.2)

omit [IsGalois ℚ E] in
include hu he in
theorem part597 (a : Fin p.A) (i : ↥d.positiveMass) (l : ↥(active596 d p i)) (T : ℝ) :
    part596 d p a i l.val T = ∑ g : Gal(E/ℚ), ∑ b : Fin (batch G),
      Test.win (window597 d p (g,(a,⟨i,l⟩),b)) (B (if s g then 0 else 1)) T := by
  have hi : Function.Injective (label592 l.val s (F i l.val)) := fun _ _ e =>
    congrArg (fun z : L × Gal(E/ℚ) × Band => z.2.1) e
  let c : Current d := .inl (.inl i)
  change project d p (onX d) a c
      (windows d p a (onX d c) T p.κ₀ p.pos (fiber596 d p i l.val)) = _
  simp only [windows,hu i l,Finset.sum_image hi.injOn,map_sum]
  refine sum_congr rfl fun g _ => sum_congr rfl fun b _ => ?_
  rw [← he i l]
  erw [project,Test.win,Test.pull_run,Cmd.pull]
  rfl

omit [IsGalois ℚ E] in
include hu he in
theorem markers597 (ho : ∀ a, p.old a = ∅) :
    (Calibration.first d p).markers = ∑ z : Gal(E/ℚ) × batch597 d p,
      Test.win (window597 d p z) (B (if s z.1 then 0 else 1)) ((G:ℝ)^300) := by
  rw [plain592 d p ho]
  unfold currentOnly
  simp only [batch597,rows597,cells597,Fintype.sum_prod_type,Fintype.sum_sigma]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [own596]
  conv_rhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun l _ => part597 d p s F B hu he a i l _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cells597
#print axioms Erdos366.Skeleton.Neutral.rows597
#print axioms Erdos366.Skeleton.Neutral.batch597
#print axioms Erdos366.Skeleton.Neutral.window597
#print axioms Erdos366.Skeleton.Neutral.part597
#print axioms Erdos366.Skeleton.Neutral.markers597
