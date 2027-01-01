import SK545End
import SK535End
import SK537End
import SK501End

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
variable {K X J I : Type} [Field K] [NumberField K] [IsGalois ℚ K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype I]
  (P : WindowPrice.Mux K A J (Fin 2 × I) N) (d : PairData181)
  (q : InfinitePlace K → I → Fin 2 → Fin (N+1) → ℚ) (u : InfinitePlace K → Fin N → ℚ)
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
local notation "S₀" => system196 d ι₀ (embedding196 K)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000

open Finset

variable (hq : ∀ v k i j, 0 < q v k i j) (hu : ∀ v j, |u v j| < 1)
local notation "W[" v "]" => (fun k => frame465 (q v k) (u v) Ω (hq v k) (hu v))
local notation "R[" v "]" => (fun (i : Fin 2 × I) j => (q v (Prod.snd i) (Prod.fst i) j:ℝ))
local notation "T[" v "]" => (fun j => (height465 (u v j):ℝ))

local notation "A[" k "]" => sub521 P k

def change546 (H M κ α η : ℝ) (n b : ℕ) (v : InfinitePlace K) : ℝ :=
  let Y := P.rig ι₀ 1 H true b
  let L := fun k => packet444 A[k] b (mirror446 ι₀ v.embedding) (W[v] k)
  let z := grid522 P b (center535 P α) R[v] T[v] κ M H α η
  amount404 Y.trial (fun i : Fin 2 × I => Y.trial.site i) (unitSet302 (noise298 P b))
      (line537 P b ι₀ H n L) (S₀).arena z (S₀).cold -
    Y.cold S₀ (wt (P.score 1 H 0 0) b)

def mean546 (v : InfinitePlace K) :=
  ∑ k, base474 A[k] (q v k) (u v) v.embedding

def budget546 (b : ℕ) (ε δ : ℝ) (v : InfinitePlace K) :=
  (b:ℝ) * ((1+ε) * mean546 P q u v + Fintype.card I * δ) +
    (Fintype.card (Fin 2 × I) : ℝ)*(1+Real.log (Nat.card (P.Assign b)))

def total546 (b : ℕ) (ε δ κ : ℝ) (g : InfinitePlace K → ℝ) :=
  (𝔼 φ : K →+* ℂ, (κ/b) * budget546 P q u b ε δ (InfinitePlace.mk φ)) +
    𝔼 φ : K →+* ℂ, g (InfinitePlace.mk φ)

variable [DecidableEq I]

theorem actual546 (κ α : ℝ)
    (hp : ∀ k s, (P.win (partner431 s,k)).cut.I ≤ (P.win (s,k)).cut.J) (hd : ∀ k s, (P.win (s,k)).d = 1)
    {ε δ : ℝ} (he : 0 < ε) (hd' : 0 < δ) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ H : ℝ in atTop,
      ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, 0 < b → ∀ η : ℝ, 0 ≤ η →
      ∀ᶠ t : ℕ in atTop, certificate298 P d (some t) H b α η κ
        (total546 P q u b ε δ κ (change546 P d q u hq hu H M κ α η n b)) := by
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  choose r h₀ hr hh using fun v k => simultaneous465 (q v k) (u v) (hq v k) (hu v) Ω
  have h := fun v : InfinitePlace K =>
    simultaneous535 P S₀ κ α W[v] R[v] T[v] (r:=r v) (h₀ v) (hr v)
      (fun τ k => hh v k τ) hp hd he hd'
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
  let z := fun v : InfinitePlace K => grid522 P b (center535 P α) R[v] T[v] κ M H α η
  let f := fun v => ev331 (noise298 P b) (S₀).arena.emb ((S₀).arena.x (z v))
  let L := fun (v : InfinitePlace K) k => packet444 A[k] b (mirror446 ι₀ v.embedding) (W[v] k)
  let y := fun v i x => f v (line537 P b ι₀ H n (L v) i x)
  let B := fun v => ∑ i : Fin 2 × I, (Leg.power (S₀).cold.lab (y v i)).atSite (Y.trial.site i)
  choose Q hQ using fun v => hH v n (hn v) b hb η hη
  have h₀ := fun v => (hQ v v).1
  have hc := fun v => (hQ v v).2.1
  refine descend545 P d b H α η κ M
    (fun v => shift384 P b (center535 P α) R[v] T[v])
    (fun v => noise384 P b (center535 P α) R[v] T[v]) (budget546 P q u b ε δ)
    (phases526 (m:=m) P b w) (fun j => legal526 P b w j hw.pow_eq_one)
    (fun v => Q v v) h₀ B hc ?_
  intro v τ hv z' hz
  obtain ⟨g,hg,hc',hm'⟩ := (hQ v v).2.2 τ hv z' hz
  refine ⟨g,hg,?_,hm'⟩
  have heq : (∑ k, mean468 A[k] τ ι₀ (W[v] k)) = mean546 P q u v := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [restrict474]
    exact invariant474 _ _ _ _ _ (hv.symm.trans (InfinitePlace.mk_embedding v).symm)
  rw [rate535,heq] at hc'
  exact hc'

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.change546
#print axioms Erdos366.Skeleton.Neutral.mean546
#print axioms Erdos366.Skeleton.Neutral.budget546
#print axioms Erdos366.Skeleton.Neutral.total546
#print axioms Erdos366.Skeleton.Neutral.actual546
