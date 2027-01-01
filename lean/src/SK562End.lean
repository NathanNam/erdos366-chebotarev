import SK561End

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


open Gauss PowerPrice OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators
attribute [local instance] Cone.costs
variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype D]
  (P : WindowPrice.Mux K A J D N) (d : PairData181)

local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
local notation "S₀" => system196 d ι₀ (embedding196 K)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

theorem descend562 (b : ℕ) (H α η κ M : ℝ)
    (s : InfinitePlace K → ν[b] → ℝ) (hs : ∀ v l, l ∈ noise298 P b → s v l = 0)
    (budget : InfinitePlace K → ℝ)
    {Λ : InfinitePlace K → Type} [∀ v, Fintype (Λ v)] [∀ v, Nonempty (Λ v)]
    (χ : ∀ v, Λ v → ν[b] → Ω) (hχ : ∀ v j, phases209 (χ v j))
    (Q : InfinitePlace K → P.Assign b → (D → Fin (Nat.card (P.Assign b))) → aux342 P b Ω)
    (h₀ : ∀ v x k, (∀ a, k a = 0) → Q v x k = 0)
    (B : InfinitePlace K → Body (S₀).cold.lab (P.Assign b)) :
    letI := Fintype.ofFinite (P.Assign b)
    let D := recode290 (Rig.trial (P.rig ι₀ 1 H true b)) (route290 P b)
    let U := noise298 P b
    let z := fun v : InfinitePlace K => (S₀).arena.x
      (pad (modeW291 P b true (sensorW210 P H b α η)) +
        fun o : Option ν[b] => (κ/b) * o.elim (-M) (s v))
    (∀ v, (⟨D.gears.idx,D.gears.lay,original300 D U (Q v) (S₀).arena.emb (z v)⟩ :
        Fam (S₀).cold.lab.K (P.Assign b)) ∈ (B v).lower) →
    (∀ (v : InfinitePlace K) (τ : Ω →+* ℂ), v = InfinitePlace.mk (τ.comp ι₀) →
      ∀ t : Option ν[b] → ℂ,
      (∀ o, ‖t o‖ = Real.exp (o.elim (-M) (fun l =>
        s v l - (b:ℝ) * sensorF210 P b α l))) →
      ∃ g : Λ v → P.Assign b → ℝ,
        (∀ j x, 0 ≤ g j x) ∧
        (𝔼 j, 𝔼 x, g j x) ≤ budget v ∧
        ∀ j x, (∑ᶠ l, ‖original300 D U (Q v) τ
          (fun o => τ (lift209 (χ v j) o) * t o) x l‖^2) ≤ Real.exp (2*g j x)) →
    ∀ᶠ n : ℕ in atTop, certificate298 P d (some n) H b α η κ
      ((𝔼 φ : K →+* ℂ, (κ/b) * budget (InfinitePlace.mk φ)) +
        𝔼 φ : K →+* ℂ, extra545 P d H b B (InfinitePlace.mk φ)) := by
  intro D U z hc ha
  refine descend545 P d b H α η κ M s hs budget
    (product561 χ) (legal561 χ hχ) Q h₀ B hc ?_
  intro v τ hv t ht
  let R := fun o : Option ν[b] => Real.exp (o.elim (-M) (fun l =>
    s v l - (b:ℝ) * sensorF210 P b α l))
  let cost := fun (u : Option ν[b] → ℂ) (x : P.Assign b) =>
    ∑ᶠ l, ‖original300 D U (Q v) τ u x l‖^2
  let := Fintype.ofFinite (P.Assign b)
  exact shells561 χ hχ v τ R cost (budget v) (ha v τ hv) t ht

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.descend562
