import SK226End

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


open PowerPrice
variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ}
  (P : WindowPrice.Mux K A J D N)
local notation "ν[" a "]" => Var (P.Assign a) P.Term

/-- Give each signal its chosen squared radius. Marker coordinates
retain the undeformed penalty at every index. -/
def shiftVar244 (b : ℝ) (target : ∀ i : D, P.Term i → ℝ) : ν[b] → ℝ :=
  PowerPrice.extend (P.Assign b) (fun i k => Real.log (target i k) / 2) 0

theorem radii244 (b α M : ℝ) (target : ∀ i : D, P.Term i → ℝ)
    (ht : ∀ i k, 0 < target i k) (z : Option ν[b] → ℂ)
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-M)
      (fun l => shiftVar244 P b target l - b * sensorF210 P b α l))) :
    (∀ i k, ‖sig (fun j => z (some j)) i k‖^2 = target i k) ∧
    ∀ (h : ν[b] → Bool) (i : D) (k : Fin (Nat.card (P.Assign b))),
      ‖if h (.inr (i,k)) then -z (some (.inr (i,k))) else z (some (.inr (i,k)))‖ =
        Real.exp (-b * pen (P.weight i * Real.exp (-2*α)) b k.val) := by
  constructor
  · intro i k
    simp [sig,hz,shiftVar244,sensorF210,PowerPrice.extend]
    rw [sq,← Real.exp_add,add_halves,Real.exp_log (ht i k)]
  intro h i k
  split <;> simp [hz,shiftVar244,sensorF210,PowerPrice.extend,charges]

/-- The shifted torus can be chosen for every allocation of positive
squared signal radii, uniformly in the auxiliary coordinate. -/
theorem shift244 (b α M : ℝ) (target : ∀ i : D, P.Term i → ℝ)
    (ht : ∀ i k, 0 < target i k) :
    ∃ s : ν[b] → ℝ, (∀ i k, s (.inr (i,k)) = 0) ∧
    ∀ z : Option ν[b] → ℂ, (∀ o, ‖z o‖ = Real.exp (o.elim (-M)
      (fun l => s l - b * sensorF210 P b α l))) →
    (∀ i k, ‖sig (fun j => z (some j)) i k‖^2 = target i k) ∧
    ∀ (h : ν[b] → Bool) (i : D) (k : Fin (Nat.card (P.Assign b))),
      ‖if h (.inr (i,k)) then -z (some (.inr (i,k))) else z (some (.inr (i,k)))‖ =
        Real.exp (-b * pen (P.weight i * Real.exp (-2*α)) b k.val) :=
  ⟨shiftVar244 P b target,fun _ _ => rfl,radii244 P b α M target ht⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shiftVar244
#print axioms Erdos366.Skeleton.Neutral.radii244
#print axioms Erdos366.Skeleton.Neutral.shift244
