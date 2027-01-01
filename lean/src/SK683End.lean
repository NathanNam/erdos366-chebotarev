import SK682End
import SK668End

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


open Erdos366.Sim
variable {I D : Type} [Fintype D] [DecidableEq D]
    {bs : List (Erdos366.Chain.Link I D)} {e : D → I}
set_option maxHeartbeats 4200000
set_option maxRecDepth 17000

open Gauss PowerPrice Finset WindowPrice Erdos366.Change
variable {F : Type} [Field F] {K X J : Type} [Field K] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J D bs.length) (b : ℝ)
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (τ : F →+* ℂ) (z : Option (Var (P.Assign b) P.Term) → ℂ)

open Matrix Erdos366.Head Erdos366.Chain Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable [Fintype J] [Fintype I] [Fintype X]
    (φ : K →+* ℂ) (C : D → ℝ) (R : D → Fin (bs.length+1) → ℝ)
    (T : Fin bs.length → ℝ) (p : D → ℝ) (μ : ℕ → D → ℂ)
local notation "ρ₀" => radii663 hb C R T
set_option maxHeartbeats 14000000
set_option maxRecDepth 33000

open scoped BigOperators
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Erdos366.Hermite
variable [Nonempty X] [DecidableEq I]
    [CharZero F] [IsAlgClosed F] (ι a : K →+* F)
    (H : ℝ) (w η : F)
local notation "ν₀" => Var (P.Assign b) P.Term
local notation "U₁" => noise298 P b
local notation "V₁" => aux342 P b F
local notation "Y₁" => recode290 (Rig.trial (P.rig ι 1 H true b)) (route290 P b)
local notation "Λ₁" => labels668 I bs.length N

def phase683 (bs : List (Erdos366.Chain.Link I D)) (e : D → I)
    (W : WindowPrice.Mux K A J D bs.length) (b : ℝ) (w η : F)
    (j : labels668 I bs.length N) := rotate659 W b w η j.2 (code662 bs e j.1)

omit [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X] [Fintype J]
    [CharZero F] [IsAlgClosed F] in
theorem phaseLaw683 (hw : IsPrimitiveRoot w N) (hη : IsPrimitiveRoot η 4)
    (hn : 0 < N) (j : Λ₁) : phases209 (phase683 bs e P b w η j) :=
  finite659 P b w η j.2 (code662 bs e j.1) hw.pow_eq_one hn hη.pow_eq_one

theorem cap683 [NeZero N] (hw : IsPrimitiveRoot w N) (hη : IsPrimitiveRoot η 4)
    (L : P.Assign b → D → V₁) (Z : Matrix D D V₁) (B : ℕ) (hB : 0 < B)
    (Q : P.Assign b → (D → Fin (Nat.card (P.Assign b))) → V₁)
    (hb₀ : 0 < b) (α m ε δ : ℝ)
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-m) (fun j => shift384 P b C R T j -
        b*sensorF210 P b α j)))
    (hc : C = fun i => -(Real.log (b*(P.weight i * Real.exp (-2*α))/B))/2)
    (hq : ∀ (v : Option ν₀ → ℂ) x k, original300 Y₁ U₁ Q τ v x k =
      (∏ i : D, PowerPrice.mark (send290 (route290 P b) (v ∘ some)) i (k i)) *
      hermiteR B (ev331 U₁ τ v ∘ L x) (Z.map (ev331 U₁ τ v)) (index250 (X:=P.Assign b) k)) :
    letI := Fintype.ofFinite (P.Assign b)
    let χ := phase683 (N:=N) bs e P b w η
    let v := fun j o => τ (lift209 (χ j) o) * z o
    let t := score668 (N:=N) P b hb τ z ι H w η ρ₀ p μ
    (𝔼 j, 𝔼 x, t j x) ≤ price668 P hb φ p μ + ε →
    (∀ (u : Option ν₀ → ℂ),
      (∀ o, ‖u o‖ = Real.exp (o.elim (-m) (fun j => shift384 P b C R T j -
        b*sensorF210 P b α j))) →
      ∀ x : P.Assign b,
      let ev := ev331 U₁ τ u
      let W := Z.map ev
      let s := measured666 P b hb τ u ι H x ρ₀ (tail p) μ
      W.IsSymm ∧ ‖two251 C W‖ < 1 ∧
        |Erdos366.Change.Q (two251 C W) (one251 C (ev ∘ L x))/2 - score655 s/2| < δ) →
    ∃ g : Λ₁ → P.Assign b → ℝ, (∀ j x, 0 ≤ g j x) ∧
      (𝔼 j, 𝔼 x, g j x) ≤ (B:ℝ)*((price668 P hb φ p μ + ε)/2 + δ) +
        (Fintype.card D : ℝ)*(1+Real.log (Nat.card (P.Assign b))) ∧
      ∀ j x, (∑ᶠ k, ‖original300 Y₁ U₁ Q τ (v j) x k‖^2) ≤ Real.exp (2*g j x) := by
  let := Fintype.ofFinite (P.Assign b)
  intro χ v t ht hu
  have hn := NeZero.pos N
  refine envelope682 P b hb₀ B hB α χ (phaseLaw683 P b w η hw hη hn) τ z
    (shift384 P b C R T) m (fun _ _ => rfl) hz
    (fun j x => ev331 U₁ τ (v j) ∘ L x) (fun j => Z.map (ev331 U₁ τ (v j)))
    (fun j => original300 Y₁ U₁ Q τ (v j)) t _ ε δ (fun j => hq (v j)) ht ?_
  intro j x
  have hv (o : Option ν₀) : ‖v j o‖ = ‖z o‖ :=
    radius659 P b w η j.2 (code662 bs e j.1) τ z hw.pow_eq_one hn hη.pow_eq_one o
  have h := hu (v j) (fun o => (hv o).trans (hz o)) x
  subst C
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.phase683
#print axioms Erdos366.Skeleton.Neutral.phaseLaw683
#print axioms Erdos366.Skeleton.Neutral.cap683
