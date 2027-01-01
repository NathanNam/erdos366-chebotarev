import SK819End
import SK837End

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


open Finset WindowPrice Erdos366.Register
set_option maxHeartbeats 3700000
set_option maxRecDepth 23000
variable {I J C : Type} (neg : C → Prop) [DecidablePred neg] {k l : ℕ}

def flip840 (F : ℝ → ℝ) (g : C) (x : ℝ) := if neg g then -F (-x) else F x

theorem tally840 [Fintype I] (B : I → Band) (u : I → C) {κ : ℝ}
    (s : Spacing.Data k) (σ : I ≃ Fin k)
    (hp : ∀ i, s.p (σ i) = κ / (B i).lo) (hq : ∀ i, s.q (σ i) = κ / (B i).hi)
    (hn : ∀ i, s.b (σ i) < 0 ↔ neg (u i)) (F : ℝ → ℝ) :
    (∑ i, (F (s.b i) - F (s.a i))) =
      tally817 univ u (fun i => endpoints837 κ (B i)) (flip840 neg F) := by
  rw [← σ.sum_comp (fun i => F (s.b i) - F (s.a i))]
  refine sum_congr rfl fun i _ => ?_
  simp only [endpoints837,flip840,← hp i,← hq i,Spacing.Data.p,Spacing.Data.q,hn i]
  split
  · simp only [neg_neg]; ring
  rfl

theorem both840 [Fintype I] [Fintype J] (B : I → Band) (u : I → C)
    (D : J → Band) (v : J → C) {κ : ℝ}
    (he : ∀ F, tally817 univ u (fun i => endpoints837 κ (B i)) F =
      tally817 univ v (fun j => endpoints837 κ (D j)) F)
    (s : Spacing.Data k) (σ : I ≃ Fin k)
    (hp : ∀ i, s.p (σ i) = κ / (B i).lo) (hq : ∀ i, s.q (σ i) = κ / (B i).hi)
    (hn : ∀ i, s.b (σ i) < 0 ↔ neg (u i))
    (t : Spacing.Data l) (τ : J ≃ Fin l)
    (hp' : ∀ j, t.p (τ j) = κ / (D j).lo) (hq' : ∀ j, t.q (τ j) = κ / (D j).hi)
    (hn' : ∀ j, t.b (τ j) < 0 ↔ neg (v j)) :
    s.r = t.r ∧ interaction802 s = interaction802 t := by
  apply signed819
  intro F
  rw [tally840 neg B u s σ hp hq hn,tally840 neg D v t τ hp' hq' hn',he]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.flip840
#print axioms Erdos366.Skeleton.Neutral.tally840
#print axioms Erdos366.Skeleton.Neutral.both840
