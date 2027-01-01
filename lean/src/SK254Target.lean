import SK252End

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
variable {K X J : Type} [Field K] {A : Env X}
  (P : WindowPrice.Mux K A J (Fin 2) 1)
local notation "ν[" r "]" => Var (P.Assign r) P.Term

/-- In each sensor all first-slot variables have the same squared
amplitude. All terminal variables, including the silent one, share a
second squared amplitude. Penalty coordinates have zero shift. -/
theorem target254 (r α M : ℝ) (C : Fin 2 → ℝ) {u v a b : ℝ}
    (hu : 0 < u) (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) :
    ∃ s : ν[r] → ℝ, (∀ i k, s (.inr (i,k)) = 0) ∧
    ∀ z : Option ν[r] → ℂ, (∀ o, ‖z o‖ = Real.exp (o.elim (-M)
      (fun l => s l - r * sensorF210 P r α l))) →
    (∀ k, ‖amp252 C z 0 (0,k)‖^2 = u) ∧ (∀ k, ‖amp252 C z 1 (0,k)‖^2 = v) ∧
    (∀ k, ‖amp252 C z 0 (1,some k)‖^2 = a) ∧
    (∀ k, ‖amp252 C z 1 (1,some k)‖^2 = b) := by
  let t : ∀ i, P.Term i → ℝ := fun i k =>
    if i = 0 then (if k.1 = 0 then u else a) else (if k.1 = 0 then v else b)
  have ht : ∀ i k, 0 < t i k := by
    intro i k
    unfold t
    split_ifs <;> assumption
  refine ⟨shiftVar244 P r (compensate252 P C t), fun _ _ => rfl, fun z hz => ?_⟩
  have h := amplitudes252 P r α M C t ht z hz
  refine ⟨fun k => ?_,fun k => ?_,fun k => ?_,fun k => ?_⟩
  · simpa [t] using h 0 (0,k)
  · simpa [t] using h 1 (0,k)
  · simpa [t] using h 0 (1,some k)
  · simpa [t] using h 1 (1,some k)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.target254
