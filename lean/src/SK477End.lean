import SK476End
import SK444End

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
variable {K X J : Type} [Field K] [NumberField K] [IsGalois ℚ K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J]
  (P : WindowPrice.Mux K A J (Fin 2) N) (d : PairData181)
  (q : Fin 2 → Fin (N+1) → ℚ) (u : Fin N → ℚ)
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
local notation "S₀" => system196 d ι₀ (embedding196 K)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
local notation "R₀" => (fun i j => (q i j:ℝ))
local notation "T₀" => (fun j => (height465 (u j):ℝ))
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (hq : ∀ i j, 0 < q i j) (hu : ∀ j, |u j| < 1)
local notation "W₀" => frame465 q u Ω hq hu

def change477 (H M κ α η : ℝ) (n b : ℕ) (v : InfinitePlace K) : ℝ :=
  let Y := P.rig ι₀ 1 H true b
  let L := packet444 P b (mirror446 ι₀ v.embedding) W₀
  let z := grid418 P κ M (center469 P α) R₀ T₀ H b α η
  amount404 Y.trial (fun i : Fin 2 => Y.trial.site i) (unitSet302 (noise298 P b))
      (output417 P b Y n L) (S₀).arena z (S₀).cold -
    Y.cold S₀ (wt (P.score 1 H 0 0) b)

theorem actual477 (κ α : ℝ)
    (hp : ∀ s, (P.win (partner431 s)).cut.I ≤ (P.win s).cut.J) (hd : ∀ s, (P.win s).d = 1)
    {ε δ : ℝ} (he : 0 < ε) (hd' : 0 < δ) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ H : ℝ in atTop,
      ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, 0 < b → ∀ η : ℝ, 0 ≤ η →
      ∀ᶠ t : ℕ in atTop, certificate298 P d (some t) H b α η κ
        (total476 P q u b ε δ κ (change477 P d q u hq hu H M κ α η n b)) := by
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  obtain ⟨m,w,hw,n₀,hM⟩ := (joint470 P S₀ q u hq hu κ α hp hd he hd').exists
  filter_upwards [hM] with M hM'
  filter_upwards [hM'] with H hH
  filter_upwards [eventually_ge_atTop n₀] with n hn
  intro b hb η hη
  let := Fintype.ofFinite (P.Assign b)
  let Y := P.rig ι₀ 1 H true b
  let z := grid418 P κ M (center469 P α) R₀ T₀ H b α η
  let f := ev331 (noise298 P b) (S₀).arena.emb ((S₀).arena.x z)
  let L := fun v : InfinitePlace K => packet444 P b (mirror446 ι₀ v.embedding) W₀
  let y := fun v i x => f (output417 P b Y n (L v) i x)
  let B := fun v => ∑ i : Fin 2, (Leg.power (S₀).cold.lab (y v i)).atSite (Y.trial.site i)
  obtain ⟨Q,hQ⟩ := hH n hn b hb η hη
  have h₀ := fun v => (hQ v).1
  have hc := fun v => (hQ v).2.1
  refine descend476 P d q u b H α η κ M ε δ (phases466 (m:=m) P b w)
    (legal466 P b w hw.pow_eq_one) Q h₀ B hc ?_
  intro τ z' hz
  obtain ⟨g,hg,hc',hm⟩ := (hQ (InfinitePlace.mk (τ.comp ι₀))).2.2 τ rfl z' hz
  refine ⟨g,hg,?_,hm⟩
  rw [rate469,restrict474] at hc'
  exact hc'

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.change477
#print axioms Erdos366.Skeleton.Neutral.actual477
