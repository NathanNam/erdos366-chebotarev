import SK477End
import SK499End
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
variable {K X J : Type} [Field K] [NumberField K] [IsGalois ℚ K] {A : Env X} {N : ℕ}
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

variable (hq : ∀ v i j, 0 < q v i j) (hu : ∀ v j, |u v j| < 1)
local notation "W[" v "]" => frame465 (q v) (u v) Ω (hq v) (hu v)
local notation "R[" v "]" => (fun i j => (q v i j:ℝ))
local notation "T[" v "]" => (fun j => (height465 (u v j):ℝ))

def change501 (H M κ α η : ℝ) (n b : ℕ) (v : InfinitePlace K) :=
  change477 P d (q v) (u v) (hq v) (hu v) H M κ α η n b v

theorem actual501 (κ α : ℝ)
    (hp : ∀ s, (P.win (partner431 s)).cut.I ≤ (P.win s).cut.J) (hd : ∀ s, (P.win s).d = 1)
    {ε δ : ℝ} (he : 0 < ε) (hd' : 0 < δ) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ H : ℝ in atTop,
      ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, 0 < b → ∀ η : ℝ, 0 ≤ η →
      ∀ᶠ t : ℕ in atTop, certificate298 P d (some t) H b α η κ
        (total500 P q u b ε δ κ (change501 P d q u hq hu H M κ α η n b)) := by
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  have h := fun v : InfinitePlace K =>
    joint499 P S₀ (q v) (u v) (hq v) (hu v) κ α hp hd he hd'
  obtain ⟨m,hm⟩ := (Filter.eventually_all.mpr h).exists
  have : NeZero (2*(m+1)) := ⟨by omega⟩
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (2*(m+1))
  choose n₀ hn₀ using fun v => hm v w hw
  filter_upwards [Filter.eventually_all.mpr hn₀] with M hM
  filter_upwards [Filter.eventually_all.mpr hM] with H hH
  filter_upwards [Filter.eventually_all.mpr (fun v => eventually_ge_atTop (n₀ v))] with n hn
  intro b hb η hη
  let := Fintype.ofFinite (P.Assign b)
  let Y := P.rig ι₀ 1 H true b
  let z := fun v : InfinitePlace K => grid418 P κ M (center469 P α) R[v] T[v] H b α η
  let f := fun v => ev331 (noise298 P b) (S₀).arena.emb ((S₀).arena.x (z v))
  let L := fun v : InfinitePlace K => packet444 P b (mirror446 ι₀ v.embedding) W[v]
  let y := fun v i x => f v (output417 P b Y n (L v) i x)
  let B := fun v => ∑ i : Fin 2, (Leg.power (S₀).cold.lab (y v i)).atSite (Y.trial.site i)
  choose Q hQ using fun v => hH v n (hn v) b hb η hη
  have h₀ := fun v => (hQ v v).1
  have hc := fun v => (hQ v v).2.1
  refine descend500 P d q u b H α η κ M ε δ (phases466 (m:=m) P b w)
    (legal466 P b w hw.pow_eq_one) (fun v => Q v v) h₀ B hc ?_
  intro τ z' hz
  let v := InfinitePlace.mk (τ.comp ι₀)
  obtain ⟨g,hg,hc',hm'⟩ := (hQ v v).2.2 τ rfl z' hz
  refine ⟨g,hg,?_,hm'⟩
  rw [rate469,restrict474] at hc'
  exact hc'

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.change501
#print axioms Erdos366.Skeleton.Neutral.actual501
