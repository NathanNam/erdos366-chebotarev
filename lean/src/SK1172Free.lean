import SK1170End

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


open Gauss PowerPrice OAI.NumberTheory.ExtendedRiemannHypothesis
variable {K B X J Λ : Type} [Field K] [Field B] [Fintype X] [Fintype J]
    {ι : J → Type} [∀ j, Fintype (ι j)] (R : Rig K X ι)
    (b : ℕ) {D : Λ → Type} [Fintype Λ] [∀ a, Fintype (D a)] (N : Λ → ℕ)
    (Q : Arena K B) (p : PriceAt B)
    (freq : ∀ a, ℕ → D a → ℝ) (t : Λ → ℝ) (S : ℝ)
    (m : (Σ a, D a) → ℝ) (α : ℝ)
    (pay : ∀ j, ι j → ℝ)

/-- The translated coefficient taps supply the whole signal at their
own site, with every other reading retained in the background. -/
theorem bodyFree1172 (V : View Plane X) (a : Plane) (i : J)
    (h : ∀ k, V.Has a (R.coeff i k)) (q : Body p.lab X) :
    Body.view p.lab V + q + Body.tap p.lab a (signal1159 R b N Q freq t S m α pay i) =
      Body.view p.lab V + q := by
  have ht : V.Has a (signal1159 R b N Q freq t S m α pay i) := by
    intro x y hxy
    simp only [signal1159,Rig.signal,h _ hxy]
  rw [add_right_comm,Body.tap,← Body.view_sup,sup_eq_left.mpr ht.copy_le]

theorem free1172 (V : View Plane X) (a : Plane) (i : J)
    (h : ∀ k, V.Has a (R.coeff i k)) (q : Body p.lab X) :
    (Body.view p.lab V + q + Body.tap p.lab a (signal1159 R b N Q freq t S m α pay i)).cost R.env =
      (Body.view p.lab V + q).cost R.env := by
  rw [bodyFree1172 R b N Q p freq t S m α pay V a i h q]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bodyFree1172
#print axioms Erdos366.Skeleton.Neutral.free1172
