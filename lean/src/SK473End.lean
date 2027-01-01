import SK471End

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


open Gauss PowerPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {S X F μ E : Type} [Field F] [Field E] {ι : S → Type}
  [Fintype S] [∀ s, Fintype (ι s)] [Finite X] [Nonempty X]
  (R : Rig F X ι) (path : Var X ι → Finset μ) (U : Finset μ)
  (jF : F →+* E) (A : Rig E X ι) (ha : mapped332 R jF = A)
  (P : X → (S → Fin (Nat.card X)) → MvPolynomial (Option μ ⊕ ↥(unitSet302 U)) F)
  (Q : X → (S → Fin (Nat.card X)) → MvPolynomial (Option μ ⊕ ↥(unitSet302 U)) E)
  (hp : ∀ x k, MvPolynomial.map jF (P x k) = Q x k)
local notation "Y₀" => recode290 R.trial path
local notation "Y₁" => recode290 A.trial path
open scoped BigOperators
set_option maxHeartbeats 1400000

include ha hp in
theorem lift473 [CharZero F] [CharZero E] [Algebra.IsAlgebraic ℚ E]
    {Λ : Type} (χ : Λ → μ → F) (ψ : Λ → μ → E)
    (hh : ∀ j o, jF (lift209 (χ j) o) = lift209 (ψ j) o)
    (σ : F →+* ℂ) :
    ∃ τ : E →+* ℂ, τ.comp jF = σ ∧
      ∀ (z : Option μ → ℂ) (j : Λ) (x : X),
        (∑ᶠ l, ‖original300 Y₀ U P σ
            (fun o => σ (lift209 (χ j) o) * z o) x l‖^2) =
        (∑ᶠ l, ‖original300 Y₁ U Q τ
            (fun o => τ (lift209 (ψ j) o) * z o) x l‖^2) := by
  obtain ⟨τ,hτ⟩ := Emb.exists_comp_eq jF σ
  refine ⟨τ,hτ,?_⟩
  intro z j x
  subst σ
  have he : (fun o => (τ.comp jF) (lift209 (χ j) o) * z o) =
      (fun o => τ (lift209 (ψ j) o) * z o) := by
    funext o
    rw [RingHom.comp_apply,hh]
  rw [he]
  exact congrArg (fun f : (S → Fin (Nat.card X)) → ℂ => ∑ᶠ l, ‖f l‖^2)
    (funext fun l => eval471 R path U jF A ha P Q hp τ _ x l)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lift473
