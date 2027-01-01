import SK298Raw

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


open Gauss OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators

open PowerPrice
attribute [local instance] Cone.costs
variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype D]
  (P : WindowPrice.Mux K A J D N)
  (d : PairData181)

local notation "E₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K E₀
local notation "U₀" => system196 d ι₀ (embedding196 K)
local notation "ν[" a "]" => Var (P.Assign a) P.Term

set_option maxHeartbeats 11000000
set_option maxRecDepth 10000

def certificate298 (m : Option ℕ) (T b α ε κ A₀ : ℝ) : Prop :=
  letI := Fintype.ofFinite (P.Assign b)
  ∃ (F : Type) (fF : Field F) (nF : @NumberField F fF),
    letI := fF
    letI := nF
    ∃ (i : K →+* F) (jF : F →+* E₀), jF.comp i = ι₀ ∧
    ∃ (Λ : Type) (fΛ : Fintype Λ), letI := fΛ
    Nonempty Λ ∧ ∃ χ : Λ → ν[b] → F, (∀ j, phases209 (χ j)) ∧
    ∃ Y : Gauss.Trial F ν[b] (P.Assign b),
      extend197 jF Y = trial298 P T b m ∧
    ∃ (W : InfinitePlace F → P.Assign b → Y.gears.idx → MvPolynomial (Option ν[b]) F)
      (s : InfinitePlace F → ν[b] → ℝ) (M H : InfinitePlace F → ℝ) (C : ℝ)
      (B : InfinitePlace F → Body (system196 d i ((embedding196 K).comp jF)).cold.lab (P.Assign b)),
      let w := modeW291 P b m.isSome (sensorW210 P T b α ε)
      let f := sensorF210 P b α
      (∀ v x, atOne (W v x) = Y.gears.coeff x) ∧
      (∀ v, (deform197 Y (W v)).mapCoeff
        ((system196 d i ((embedding196 K).comp jF)).arena.eval
          (pad w + fun o : Option ν[b] => (κ/b) * o.elim (-M v) (s v))) ∈ (B v).lower) ∧
      (∀ (v : InfinitePlace F) (z : Option ν[b] → ℂ),
        (∀ j, ‖z j‖ = Real.exp (j.elim (-M v) (fun l => s v l - b * f l))) →
        ∃ g : Λ → P.Assign b → ℝ,
          (∀ j x, 0 ≤ g j x + C) ∧ (𝔼 j, 𝔼 x, g j x) ≤ H v ∧
          ∀ j x, (∑ᶠ k, ‖MvPolynomial.eval₂Hom v.embedding
            (fun o => v.embedding (lift209 (χ j) o) * z o) (W v x k)‖^2) ≤ Real.exp (2*g j x)) ∧
      (∑ v : InfinitePlace F, (Place.inf v).weight * ((κ/b)*H v +
        ((Body.view (system196 d i ((embedding196 K).comp jF)).cold.lab Y.tap + B v).cost Y.env -
          (P.rig ι₀ 1 T true b).cold U₀ (wt (P.score 1 T 0 0) b)))) ≤ A₀


/-- Previous witnesses are still accepted. No inverse coordinates
are needed when the polynomial coefficients do not use conjugate noise. -/
theorem old298 (a : Bool) (T b α ε κ A₀ : ℝ) :
    certificate291 P d a T b α ε κ A₀ ↔
      certificate298 P d (if a then some 0 else none) T b α ε κ A₀ := by
  cases a <;> rfl

theorem descended298 (T b : ℝ) (m : Option ℕ) (U : Finset E₀) :
    ∃ F : IntermediateField K E₀, FiniteDimensional K F ∧ (∀ z ∈ U, z ∈ F) ∧
      ∃ B : Gauss.Trial F ν[b] (P.Assign b),
        extend197 F.val.toRingHom B = trial298 P T b m :=
  descent210 _ U


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.certificate298
#print axioms Erdos366.Skeleton.Neutral.old298
#print axioms Erdos366.Skeleton.Neutral.descended298
