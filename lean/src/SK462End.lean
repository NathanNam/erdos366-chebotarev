import SK383End
import SK392End
import SK431End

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


open Gauss PowerPrice Erdos366.Hermite
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J : Type} [Field K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J]
  (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ)
  {F : Type} [Field F] (R : Rig F (P.Assign b) P.Term)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "V₀" => aux342 P b F
local notation "Y₀" => recode290 R.trial (route290 P b)
set_option maxHeartbeats 9500000

open scoped Matrix.Norms.L2Operator
theorem common462 (n m : ℕ) (hm : 0 < m) (hb : 0 < b)
    (L : P.Assign b → Data382 V₀ N) (x₀ : P.Assign b)
    (hsame : shared431 P b L x₀)
    (Q : P.Assign b → (Fin 2 → Fin (Nat.card (P.Assign b))) → V₀) :
    let D : V₀ := MvPolynomial.X (Sum.inl none)
    let pair := fun x => pair382 P b R f₀ n D x (L x)
    let W := diff331 (F:=F) U₀ • matrix382 (pair x₀).x
    (∀ (σ : F →+* ℂ) (v : Option ν[b] → ℂ) x k,
        original300 Y₀ U₀ Q σ v x k =
          (∏ s : Fin 2, PowerPrice.mark (send290 (route290 P b) (v ∘ some)) s (k s)) *
          hermiteR m (ev331 U₀ σ v ∘ line382 (pair x)) (W.map (ev331 U₀ σ v))
            (index250 (X:=P.Assign b) k)) →
      ∀ (α : ℝ) (χ : ν[b] → F), phases209 χ →
      ∀ (τ : F →+* ℂ) (z : Option ν[b] → ℂ) (s : ν[b] → ℝ) (M : ℝ),
      (∀ i k, s (.inr (i,k)) = 0) →
      (∀ i, ‖z i‖ = Real.exp (i.elim (-M) (fun l => s l - b*sensorF210 P b α l))) →
      ∀ (x : P.Assign b) (p q : V₀) (w : Raw337 V₀),
      pair382 P b R f₀ n D x (L x) = twist337 p q w →
      let u := fun o => τ (lift209 χ o) * z o
      let φ := ev331 U₀ τ u
      let C := fun i => -(Real.log (b*(P.weight i * Real.exp (-2*α))/m))/2
      let g := (m:ℝ)*value338 (φ D) (map337 φ w)/2 +
        (Fintype.card (Fin 2) : ℝ)*(1+Real.log (Nat.card (P.Assign b)))
      ‖(Real.exp (-C 0):ℂ)*φ p‖ = 1 → ‖(Real.exp (-C 1):ℂ)*φ q‖ = 1 →
      ‖block341 (φ D) (map337 φ w)‖ < 1 →
      0 ≤ g ∧ (∑ᶠ k, ‖original300 Y₀ U₀ Q τ u x k‖^2) ≤ Real.exp (2*g) := by
  intro D pair W h α χ hχ τ z s M hs hz x p q w hw u φ C g hp hq hx
  obtain ⟨hc,hC,hr,ht,hu⟩ := hsame x
  have same : (pair x).x = (pair x₀).x :=
    shared391 P b R f₀ n D x x₀ (L x) (L x₀) hc hC hr ht hu
  obtain ⟨hW,hn,he⟩ := cost383 φ C D p q w hp hq hx
  have hv := actual342 P hb m hm α χ hχ τ z s M hs hz
    (φ ∘ line382 (twist337 p q w)) (((1-D) • matrix382 (twist337 p q w).x).map φ)
    (fun k => original300 Y₀ U₀ Q τ u x k) (fun k => by
      have h' := h τ u x k
      dsimp only [W] at h'
      rw [← same] at h'
      rw [← hw]
      exact h') hW hn
  have hcost : (m:ℝ)*Erdos366.Change.Q
      (two251 C (((1-D) • matrix382 (twist337 p q w).x).map φ))
      (one251 C (φ ∘ line382 (twist337 p q w))) / 2 +
      (Fintype.card (Fin 2):ℝ)*(1+Real.log (Nat.card (P.Assign b))) = g := by
    rw [he]
  exact ⟨hv.1.trans_eq hcost,hv.2.trans_eq (congrArg (fun t => Real.exp (2*t)) hcost)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.common462
