import SK522End
import SK466End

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


open PowerPrice Finset WindowPrice Gauss Erdos366.Prices.Cut Asymptotic
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J I : Type} [Field K] {A : Env X} {N : ℕ}
  (P : Mux K A J (Fin 2 × I) N) (k : I) (b : ℝ)
variable [Fintype I] [Fintype X] [Fintype J]
local notation "ν₀" => Var (P.Assign b) P.Term
local notation "S₀" => sub521 P k
local notation "ν₁" => Var (Mux.Assign S₀ b) (Mux.Term S₀)
set_option maxHeartbeats 9500000
variable {F : Type} [Field F] {m : ℕ} (w : F) (j : cycle466 m N)

def phases526 : ν₀ → F
  | .inl ⟨(s,a),t⟩ => phases466 (sub521 P a) b w j (.inl ⟨s,t⟩)
  | .inr _ => 1

omit [Fintype X] [Fintype I] [Fintype J] in
theorem legal526 (hw : w^(2*(m+1)) = 1) : phases209 (phases526 P b w j) := by
  rintro (⟨⟨s,a⟩,t⟩|u)
  · exact legal466 (sub521 P a) b w hw j (.inl ⟨s,t⟩)
  · exact ⟨1, Nat.zero_lt_one, one_pow _⟩

theorem agree526 (v : ν₁) :
    phases526 P b w j (slot522 P k b v) = phases466 S₀ b w j v := by
  rcases v with ⟨s,t⟩|⟨s,i⟩ <;> rfl

theorem spin526 (τ : F →+* ℂ) (z : Option (Var (P.Assign b) P.Term) → ℂ) :
    (fun o => τ (lift209 (phases526 P b w j) o) * z o) ∘ Option.map (slot522 P k b) =
      spin453 S₀ b w j.1 j.2.1 j.2.2 τ (z ∘ Option.map (slot522 P k b)) :=
  funext (fun o => match o with
    | none => rfl
    | some v => congrArg (fun a => τ a * z (some (slot522 P k b v))) (agree526 P k b w j v))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.phases526
#print axioms Erdos366.Skeleton.Neutral.legal526
#print axioms Erdos366.Skeleton.Neutral.agree526
#print axioms Erdos366.Skeleton.Neutral.spin526
