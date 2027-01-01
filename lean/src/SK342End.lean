import SK342Point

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


open PowerPrice Erdos366.Hermite
variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype D]
  (P : WindowPrice.Mux K A J D N)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 8500000
open scoped Matrix.Norms.L2Operator BigOperators
variable {F : Type} [Field F] [Algebra ℚ F]
open Finset

abbrev aux342 (r : ℝ) (F : Type) [Field F] :=
  MvPolynomial (Option ν[r] ⊕ ↥(unitSet302 (noise298 P r))) F

theorem family342 {r : ℝ} (hr : 0 < r) (R : Rig F (P.Assign r) P.Term)
    (B : ℕ) (hB : 0 < B)
    (L : P.Assign r → Fin N → (D → aux342 P r F) → D → aux342 P r F)
    (H : P.Assign r → Matrix D D (aux342 P r F)) :
    let U := noise298 P r
    let Y := recode290 R.trial (route290 P r)
    ∃ Q : P.Assign r → (D → Fin (Nat.card (P.Assign r))) → aux342 P r F,
    (∀ x k, (∀ i, k i = 0) → Q x k = 0) ∧
    ∀ (α : ℝ) (χ : ν[r] → F), phases209 χ →
    ∀ (τ : F →+* ℂ) (z : Option ν[r] → ℂ) (s : ν[r] → ℝ) (M : ℝ),
    (∀ i k, s (.inr (i,k)) = 0) →
    (∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l => s l - r*sensorF210 P r α l))) →
    ∀ x : P.Assign r,
    let u := fun o => τ (lift209 χ o) * z o
    let C := fun i => -(Real.log (r*(P.weight i * Real.exp (-2*α))/B))/2
    let y := ev331 U τ u ∘ send334 P r R L x
    let W := (diff331 (F:=F) U • H x).map (ev331 U τ u)
    let g := (B:ℝ)*Erdos366.Change.Q (two251 C W) (one251 C y)/2 +
        (Fintype.card D : ℝ)*(1+Real.log (Nat.card (P.Assign r)))
    W.IsSymm → ‖two251 C W‖ < 1 →
    0 ≤ g ∧ (∑ᶠ k, ‖original300 Y U Q τ u x k‖^2) ≤ Real.exp (2*g) := by
  intro U Y
  obtain ⟨Q,h₀,h⟩ := window334 P r R L B H
  refine ⟨Q,h₀,?_⟩
  intro α χ hχ τ z s M hs hz x u C y W g hW hn
  have hv := actual342 P hr B hB α χ hχ τ z s M hs hz y W
    (fun k => original300 Y U Q τ u x k) (h ℂ τ u x) hW hn
  exact hv


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.aux342
#print axioms Erdos366.Skeleton.Neutral.family342
