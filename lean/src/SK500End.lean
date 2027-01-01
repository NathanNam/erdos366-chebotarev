import SK476End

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
variable {K X J : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J]
  (P : WindowPrice.Mux K A J (Fin 2) N) (d : PairData181)
  (q : InfinitePlace K → Fin 2 → Fin (N+1) → ℚ) (u : InfinitePlace K → Fin N → ℚ)
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
local notation "S₀" => system196 d ι₀ (embedding196 K)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000

open Finset

def localBase500 (φ : K →+* ℂ) :=
  base474 P (q (InfinitePlace.mk φ)) (u (InfinitePlace.mk φ)) φ

def budget500 (b : ℕ) (ε δ : ℝ) (φ : K →+* ℂ) :=
  (b:ℝ) * ((1+ε) * localBase500 P q u φ + δ) +
    (Fintype.card (Fin 2) : ℝ)*(1+Real.log (Nat.card (P.Assign b)))

omit [Nonempty X] in
theorem pool500 {F : Type} [Field F] [NumberField F] (b : ℕ) (ε δ κ : ℝ) (i : K →+* F) (g : InfinitePlace K → ℝ) :
    (∑ v : InfinitePlace F, (Place.inf v).weight *
      ((κ/b) * budget500 P q u b ε δ (v.embedding.comp i) +
       g (InfinitePlace.mk (v.embedding.comp i)))) =
    (κ/b) * ((b:ℝ) * ((1+ε) * (𝔼 φ, localBase500 P q u φ) + δ) +
      (Fintype.card (Fin 2) : ℝ)*(1+Real.log (Nat.card (P.Assign b)))) +
      𝔼 φ : K →+* ℂ, g (InfinitePlace.mk φ) := by
  have he := trace475 i (fun φ => (κ/b) * budget500 P q u b ε δ φ) g
    (fun φ ψ e => by rw [budget500,budget500,localBase500,localBase500,e,invariant474 P _ _ φ ψ e])
  simp only [budget500,expect_add_distrib,Fintype.expect_const,← mul_expect] at he
  exact he

def total500 (b : ℕ) (ε δ κ : ℝ) (g : InfinitePlace K → ℝ) : ℝ :=
    (κ/b) * ((b:ℝ) * ((1+ε) * (𝔼 φ, localBase500 P q u φ) + δ) +
      (Fintype.card (Fin 2) : ℝ)*(1+Real.log (Nat.card (P.Assign b)))) +
      𝔼 φ : K →+* ℂ, g (InfinitePlace.mk φ)

theorem descend500 (b : ℕ) (H α η κ M ε δ : ℝ)
    {Λ : Type} [Fintype Λ] [Nonempty Λ]
    (χ : Λ → ν[b] → Ω) (hχ : ∀ j, phases209 (χ j))
    (Q : InfinitePlace K → P.Assign b → (Fin 2 → Fin (Nat.card (P.Assign b))) → aux342 P b Ω)
    (h₀ : ∀ v x k, (∀ a, k a = 0) → Q v x k = 0)
    (B : InfinitePlace K → Body (S₀).cold.lab (P.Assign b)) :
    letI := Fintype.ofFinite (P.Assign b)
    let D := recode290 (Rig.trial (P.rig ι₀ 1 H true b)) (route290 P b)
    let U := noise298 P b
    let z := fun v : InfinitePlace K => (S₀).arena.x (grid418 P κ M (center469 P α) (fun i j => (q v i j:ℝ)) (fun j => (height465 (u v j):ℝ)) H b α η)
    (∀ v, (⟨D.gears.idx,D.gears.lay,original300 D U (Q v) (S₀).arena.emb (z v)⟩ :
        Fam (S₀).cold.lab.K (P.Assign b)) ∈ (B v).lower) →
    (∀ (τ : Ω →+* ℂ) (t : Option ν[b] → ℂ),
      shell455 P b t α M (center469 P α) (fun i j => (q (InfinitePlace.mk (τ.comp ι₀)) i j:ℝ)) (fun j => (height465 (u (InfinitePlace.mk (τ.comp ι₀)) j):ℝ)) →
      ∃ g : Λ → P.Assign b → ℝ,
        (∀ j x, 0 ≤ g j x) ∧
        (𝔼 j, 𝔼 x, g j x) ≤ budget500 P q u b ε δ (τ.comp ι₀) ∧
        ∀ j x, (∑ᶠ l, ‖original300 D U (Q (InfinitePlace.mk (τ.comp ι₀))) τ
          (fun o => τ (lift209 (χ j) o) * t o) x l‖^2) ≤ Real.exp (2*g j x)) →
    ∀ᶠ n : ℕ in atTop, certificate298 P d (some n) H b α η κ
      (total500 P q u b ε δ κ (extra476 P d H b B)) := by
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  intro D U z hc ha
  let := Fintype.ofFinite (P.Assign b)
  obtain ⟨F,hF,R,ψ,W,hR,hY,hψ,hh,hW,hw⟩ := common472 P b H χ hχ Q h₀
  let : FiniteDimensional K F := hF
  let nf : NumberField F := NumberField.of_module_finite K F
  let i := algebraMap K F
  let jF := F.val.toRingHom
  let Y := recode290 R.trial (route290 P b)
  let a := fun v : InfinitePlace F => InfinitePlace.mk (v.embedding.comp i)
  let s := fun v : InfinitePlace K => shift384 P b (center469 P α) (fun i j => (q v i j:ℝ)) (fun j => (height465 (u v j):ℝ))
  refine cap302 P d H b α η κ _ i jF rfl ψ hψ Y _ (one332 R (route290 P b))
    hY (fun v => W (a v)) (fun v => s (a v)) (fun _ => M)
    (fun v => budget500 P q u b ε δ (v.embedding.comp i)) 0 (fun v => B (a v))
    (fun v => hw (a v)) (fun v => noise384 P b (center469 P α) (fun i j => (q (a v) i j:ℝ)) (fun j => (height465 (u (a v) j):ℝ))) ?_ ?_ ?_
  · intro S w v
    have h := family471 R (route290 P b) U jF _ hR _ _ (hW (a v)) (S₀).arena.emb (z (a v))
    exact h.symm ▸ hc (a v)
  · intro v t ht
    obtain ⟨τ,hτ,he⟩ := lift473 R (route290 P b) U jF _ hR _ _ (hW (a v)) ψ χ hh v.embedding
    have hr : τ.comp ι₀ = v.embedding.comp i := by rw [← hτ]; rfl
    have htv : shell455 P b t α M (center469 P α)
        (fun i j => (q (InfinitePlace.mk (τ.comp ι₀)) i j:ℝ))
        (fun j => (height465 (u (InfinitePlace.mk (τ.comp ι₀)) j):ℝ)) := by
      rw [hr]
      exact ht
    obtain ⟨g,hg,hg',hm⟩ := ha τ t htv
    rw [hr] at hg' hm
    refine ⟨g,fun j x => by simpa only [add_zero] using hg j x,hg',?_⟩
    exact fun j x => (he t j x).trans_le (hm j x)
  · have henv : R.env = (P.rig ι₀ 1 H true b).env := congrArg Rig.env hR
    have ht : R.tap = (P.rig ι₀ 1 H true b).tap := congrArg Rig.tap hR
    change (∑ v : InfinitePlace F, (Place.inf v).weight *
      ((κ/b) * budget500 P q u b ε δ (v.embedding.comp i) +
        ((Body.view (S₀).cold.lab R.tap + B (a v)).cost R.env -
          (P.rig ι₀ 1 H true b).cold S₀ (wt (P.score 1 H 0 0) b)))) ≤ _
    rw [henv,ht]
    exact (pool500 P q u b ε δ κ i (extra476 P d H b B)).le


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.localBase500
#print axioms Erdos366.Skeleton.Neutral.budget500
#print axioms Erdos366.Skeleton.Neutral.pool500
#print axioms Erdos366.Skeleton.Neutral.total500
#print axioms Erdos366.Skeleton.Neutral.descend500
