import SK816End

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


open Finset Real
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

variable {I J G : Type} (S : Finset I) (u : I → G) (D : I → ℝ × ℝ)
    (T : Finset J) (v : J → G) (E : J → ℝ × ℝ)

def tally817 (F : G → ℝ → ℝ) :=
  ∑ i ∈ S, (F (u i) (D i).2 - F (u i) (D i).1)

def mixed817 (K : G → ℝ → G → ℝ → ℝ) (c : G) (a : ℝ × ℝ) (d : G) (b : ℝ × ℝ) :=
  (K c a.2 d b.2 - K c a.2 d b.1) - (K c a.1 d b.2 - K c a.1 d b.1)

theorem nested817 (K : G → ℝ → G → ℝ → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, mixed817 K (u i) (D i) (u j) (D j)) =
    tally817 S u D (fun c a => tally817 S u D (K c a)) := by
  simp only [tally817,mixed817,sum_sub_distrib]

theorem change817 (he : ∀ F, tally817 S u D F = tally817 T v E F)
    (K : G → ℝ → G → ℝ → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, mixed817 K (u i) (D i) (u j) (D j)) =
    (∑ i ∈ T, ∑ j ∈ T, mixed817 K (v i) (E i) (v j) (E j)) := by
  rw [nested817,nested817,he]
  exact congrArg (tally817 T v E) (funext fun c => funext fun a => he (K c a))

variable [DecidableEq I] [DecidableEq J]

theorem fee817 (he : ∀ F, tally817 S u D F = tally817 T v E F)
    (K : G → ℝ → G → ℝ → ℝ)
    (hd : ∀ g a, mixed817 K g a g a = rawBetween a a)
    (hw : ∀ i ∈ S, (D i).1 ≤ (D i).2)
    (hz : ∀ j ∈ T, (E j).1 ≤ (E j).2) :
    ((∑ i ∈ S, rawOne (D i)) -
      (∑ i ∈ S, ∑ j ∈ S, if i = j then 0 else mixed817 K (u i) (D i) (u j) (D j))/2)/2 =
    ((∑ i ∈ T, rawOne (E i)) -
      (∑ i ∈ T, ∑ j ∈ T, if i = j then 0 else mixed817 K (v i) (E i) (v j) (E j))/2)/2 := by
  rw [complete816 S D (fun i j => mixed817 K (u i) (D i) (u j) (D j)) hw (fun i _ => hd (u i) (D i)),
      complete816 T E (fun i j => mixed817 K (v i) (E i) (v j) (E j)) hz (fun j _ => hd (v j) (E j)),
      change817 S u D T v E he K]
  have h := he (fun _ => H816)
  unfold tally817 at h
  rw [h]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tally817
#print axioms Erdos366.Skeleton.Neutral.mixed817
#print axioms Erdos366.Skeleton.Neutral.nested817
#print axioms Erdos366.Skeleton.Neutral.change817
#print axioms Erdos366.Skeleton.Neutral.fee817
