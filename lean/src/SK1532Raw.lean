import SK1532Rectangle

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


open Erdos366.CollisionGate Erdos366.BatchGate Erdos366.RingGate
open Erdos366.AgreeGate

omit [IsGalois ℚ E] in
theorem rawEq1532 {H p b r : ℕ} [Fact p.Prime] (s : Finset (FinPlace E))
    (hb : 0 < b) (hr : r ≤ b) (δ : 𝓞 E) (h : ∀ v ∈ s, OneStep v δ) (hH : 0 < H)
    (cover : Covers s H) (over : AboveAll s p) (split : Split E p)
    (x y : Fin b → 𝓞 E)
    (eq : reduction (actual s hb δ h) (Erdos366.BatchGate.lengths s H p b r) (vector b δ x) =
          reduction (actual s hb δ h) (Erdos366.BatchGate.lengths s H p b r) (vector b δ y)) :
    observe hr H p x = observe hr H p y := by
  by_contra bad
  let I := (Fin r → Res E (H*p)) × (Fin (b-r) → Res E H)
  let obs := observe (E := E) hr H p
  obtain ⟨u,hu⟩ := (ontoRectangle1532 (E := E) hr H p).hasRightInverse
  let f : I → Fin b → 𝓞 E := fun i =>
    if i = obs x then x else if i = obs y then y else u i
  have fx : f (obs x) = x := ite_eq_left rfl
  have fy : f (obs y) = y := by
    rw [show f (obs y) = (if obs y = obs x then x else if obs y = obs y then y else u (obs y))
      from rfl, ite_eq_right (Ne.symm bad), ite_eq_left rfl]
  have hall : Function.Surjective (fun i => obs (f i)) := by
    intro i
    refine ⟨i,?_⟩
    change obs (f i) = i
    by_cases hx : i = obs x
    · rw [hx,fx]
    by_cases hy : i = obs y
    · rw [hy,fy]
    simp only [f,ite_eq_right hx,ite_eq_right hy]
    exact hu i
  have read := full_read s hb hr δ h hH cover over split (cardRectangle1532 E hr H p) f hall
  apply bad
  apply read.1
  dsimp only
  rw [fx,fy]
  exact eq

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rawEq1532
