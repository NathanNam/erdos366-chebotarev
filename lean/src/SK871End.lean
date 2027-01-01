import SK870End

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


open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 23000

def rev871 (X : ℝ × ℝ) : ℝ × ℝ := (-X.2,-X.1)

theorem both871 (X Y : ℝ × ℝ) :
    rawBetween (rev871 X) (rev871 Y) = rawBetween X Y := by
  simp only [rawBetween,rev871,neg_sub_neg,abs_sub_comm]
  ring

theorem flip871 (X Y : ℝ × ℝ) :
    rawBetween (rev871 X) Y = rawBetween X (rev871 Y) := by
  have e : rev871 (rev871 Y) = Y := by simp [rev871]
  simpa only [e] using both871 X (rev871 Y)

theorem compare871 {A : Type} (τ : A → A) (ht : Function.Involutive τ)
    (g h : A) (X Y : ℝ × ℝ) :
    (if rep870 τ g = rep870 τ h then
      rawBetween (if rep870 τ g ≠ g then rev871 X else X)
        (if rep870 τ h ≠ h then rev871 Y else Y) else 0) =
    (if g = h then rawBetween X Y else
      if g = τ h then rawBetween X (rev871 Y) else 0) := by
  by_cases e : g = h
  · subst h
    by_cases t : rep870 τ g = g <;> simp [t,both871]
  rw [ite_eq_right e]
  by_cases t : g = τ h
  · have r := (classify870 τ ht g h).mpr (Or.inr t)
    rw [ite_eq_left r,ite_eq_left t]
    by_cases ng : rep870 τ g ≠ g
    · have hh : ¬ (rep870 τ h ≠ h) := fun nh => e (same870 τ ht r (iff_of_true ng nh))
      rw [ite_eq_left ng,ite_eq_right hh,flip871]
    have hh : rep870 τ h ≠ h := by
      intro he
      exact e ((not_not.mp ng).symm.trans (r.trans he))
    rw [ite_eq_right ng,ite_eq_left hh]
  have r : rep870 τ g ≠ rep870 τ h := fun h' => t (((classify870 τ ht g h).mp h').resolve_left e)
  rw [ite_eq_right r,ite_eq_right t]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rev871
#print axioms Erdos366.Skeleton.Neutral.both871
#print axioms Erdos366.Skeleton.Neutral.flip871
#print axioms Erdos366.Skeleton.Neutral.compare871
