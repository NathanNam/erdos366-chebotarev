import SK500End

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

def extra545 (H : ℝ) (b : ℕ) (B : InfinitePlace K → Body (S₀).cold.lab (P.Assign b))
    (v : InfinitePlace K) : ℝ :=
  let Y := P.rig ι₀ 1 H true b
  (Body.view (S₀).cold.lab Y.tap + B v).cost Y.env -
    Y.cold S₀ (wt (P.score 1 H 0 0) b)

theorem descend545 (b : ℕ) (H α η κ M : ℝ)
    (s : InfinitePlace K → ν[b] → ℝ) (hs : ∀ v l, l ∈ noise298 P b → s v l = 0)
    (budget : InfinitePlace K → ℝ)
    {Λ : Type} [Fintype Λ] [Nonempty Λ]
    (χ : Λ → ν[b] → Ω) (hχ : ∀ j, phases209 (χ j))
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
      ∃ g : Λ → P.Assign b → ℝ,
        (∀ j x, 0 ≤ g j x) ∧
        (𝔼 j, 𝔼 x, g j x) ≤ budget v ∧
        ∀ j x, (∑ᶠ l, ‖original300 D U (Q v) τ
          (fun o => τ (lift209 (χ j) o) * t o) x l‖^2) ≤ Real.exp (2*g j x)) →
    ∀ᶠ n : ℕ in atTop, certificate298 P d (some n) H b α η κ
      ((𝔼 φ : K →+* ℂ, (κ/b) * budget (InfinitePlace.mk φ)) +
        𝔼 φ : K →+* ℂ, extra545 P d H b B (InfinitePlace.mk φ)) := by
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
  refine cap302 P d H b α η κ _ i jF rfl ψ hψ Y _ (one332 R (route290 P b))
    hY (fun v => W (a v)) (fun v => s (a v)) (fun _ => M)
    (fun v => budget (a v)) 0 (fun v => B (a v))
    (fun v => hw (a v)) (fun v => hs (a v)) ?_ ?_ ?_
  · intro S w v
    have h := family471 R (route290 P b) U jF _ hR _ _ (hW (a v)) (S₀).arena.emb (z (a v))
    exact h.symm ▸ hc (a v)
  · intro v t ht
    obtain ⟨τ,hτ,he⟩ := lift473 R (route290 P b) U jF _ hR _ _ (hW (a v)) ψ χ hh v.embedding
    have hr : τ.comp ι₀ = v.embedding.comp i := by rw [← hτ]; rfl
    obtain ⟨g,hg,hg',hm⟩ := ha (a v) τ (congrArg InfinitePlace.mk hr.symm) t ht
    refine ⟨g,fun j x => by simpa only [add_zero] using hg j x,hg',?_⟩
    exact fun j x => (he t j x).trans_le (hm j x)
  · have henv : R.env = (P.rig ι₀ 1 H true b).env := congrArg Rig.env hR
    have ht : R.tap = (P.rig ι₀ 1 H true b).tap := congrArg Rig.tap hR
    change (∑ v : InfinitePlace F, (Place.inf v).weight *
      ((κ/b) * budget (a v) +
        ((Body.view (S₀).cold.lab R.tap + B (a v)).cost R.env -
          (P.rig ι₀ 1 H true b).cold S₀ (wt (P.score 1 H 0 0) b)))) ≤ _
    rw [henv,ht]
    exact (trace475 i (fun φ => (κ/b) * budget (InfinitePlace.mk φ))
      (extra545 P d H b B) (fun _ _ e => by rw [e])).le



end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extra545
#print axioms Erdos366.Skeleton.Neutral.descend545
