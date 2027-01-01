import SK1724End
import SK1708End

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


open Erdos366.Raise Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open Erdos366.BatchGate Erdos366.RingGate Finset
open scoped NumberField BigOperators
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
  {V U T : Type} [Finite V] [Nonempty V] [Finite U] [Nonempty U] [Finite T] [Nonempty T]
  (D : Env T) (A : Env V) (B : Env U) (σ : T → V × U)
  (F R : Read Z.series (fun _ => D)) (Y : Read Z.series (fun _ => B))
omit [IsGalois ℚ E]

abbrev Curve1731 := ℝ × (ℝ → Read Z.series (fun _ => B))

def regular1731 (Q : Curve1731 Z B) : Prop :=
  Q.2 0 ≤ Y ∧ ∀ θ ∈ Set.Icc (0:ℝ) 1, ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1,
    Segment Z θ (Q.2 (a * Q.1)) (Q.2 (b * Q.1))
      (Q.2 (Erdos366.Raise.mix θ (a * Q.1) (b * Q.1)))

def good1731 (Q : Curve1731 Z B) : Prop :=
  regular1731 Z B Y Q ∧ Nonempty (Attachment1724 D A B σ F R (Q.2 Q.1))

def available1731 (G : ℕ) (S : Finset (Curve1731 Z B))
    (Y₁ : Read Z.series (fun _ => B)) : Prop :=
  ∀ Q ∈ S, Q.2 (Q.1 / (G:ℝ)^2) ≤ Y₁

theorem collect1731 {J : Type} [Fintype J]
    (L : J → Read Z.series (fun _ => B) → Prop)
    (h : ∀ j, ∃ S : Finset (Curve1731 Z B), (∀ Q ∈ S, good1731 Z D A B σ F R Y Q) ∧
      ∀ Y₁, available1731 Z B G S Y₁ → L j Y₁) :
    ∃ S : Finset (Curve1731 Z B), (∀ Q ∈ S, good1731 Z D A B σ F R Y Q) ∧
      ∀ Y₁, available1731 Z B G S Y₁ → ∀ j, L j Y₁ := by
  choose S good pass using h
  refine ⟨univ.biUnion S,?_,?_⟩
  · intro Q hQ
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hQ
    exact good j Q hj
  · intro Y₁ ha j
    exact pass j Y₁ (fun Q hQ => ha Q (mem_biUnion.mpr ⟨j,mem_univ _,hQ⟩))

theorem list1731 {m : ℕ} (gain : Fin m → ℝ)
    (Q : Fin m → ℝ → Read Z.series (fun _ => B))
    (h : ∀ i, 0 < gain i → good1731 Z D A B σ F R Y (gain i,Q i)) :
    ∃ S : Finset (Curve1731 Z B), (∀ q ∈ S, good1731 Z D A B σ F R Y q) ∧
      ∀ Y₁, available1731 Z B G S Y₁ → ∀ i, 0 < gain i → Q i (gain i / (G:ℝ)^2) ≤ Y₁ := by
  let J := univ.filter (fun i => 0 < gain i)
  refine ⟨J.image (fun i => (gain i,Q i)),?_,?_⟩
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact h i (mem_filter.mp hi).2
  · intro Y₁ ha i hi
    exact ha _ (mem_image_of_mem _ (show i ∈ J from mem_filter.mpr ⟨mem_univ _,hi⟩))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Curve1731
#print axioms Erdos366.Skeleton.Neutral.regular1731
#print axioms Erdos366.Skeleton.Neutral.good1731
#print axioms Erdos366.Skeleton.Neutral.available1731
#print axioms Erdos366.Skeleton.Neutral.collect1731
#print axioms Erdos366.Skeleton.Neutral.list1731
