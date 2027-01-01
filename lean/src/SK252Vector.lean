import SK252Core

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
variable {F X : Type} [Field F] {ι : Fin 2 → Type}
local notation "ν₀" => Var X ι

/-- The same signs that twist the formal variables act independently
on the two coordinate sums of the normalized signal. -/
theorem signal252 [∀ i, Fintype (ι i)] (R : Rig F X ι)
    (C : Fin 2 → ℝ) (τ : F →+* ℂ) (z : Option ν₀ → ℂ) (x : X) (e : ν₀ → Bool) :
    one251 C (fun i => R.signal τ (sig (twist252 τ z e ∘ some)) i x) =
      ![∑ l, if e (.inl ⟨0,l⟩) then -(vector252 R C τ z x 0 l) else vector252 R C τ z x 0 l,
        ∑ l, if e (.inl ⟨1,l⟩) then -(vector252 R C τ z x 1 l) else vector252 R C τ z x 1 l] := by
  have h (i : Fin 2) :
      one251 C (fun j => R.signal τ (sig (twist252 τ z e ∘ some)) j x) i =
        ∑ l, if e (.inl ⟨i,l⟩) then -(vector252 R C τ z x i l) else vector252 R C τ z x i l := by
    rw [one251,Rig.signal,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    cases he : e (.inl ⟨i,l⟩) <;>
      simp [vector252,amp252,sig,twist252,lift209,sign226,he,mul_assoc]
  funext i
  fin_cases i
  · exact h 0
  · exact h 1

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.signal252
