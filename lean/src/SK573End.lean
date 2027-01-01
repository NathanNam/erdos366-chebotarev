import SK562End
import SK563End
import SK570End
import SK572End
import SK546End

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
variable {K X J I D : Type} [Field K] [NumberField K] [IsGalois ℚ K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype I] [Fintype D]
  (P : WindowPrice.Mux K A J D N) (d : PairData181)
  (e : InfinitePlace K → (Fin 2 × I) ≃ D)
  (q : InfinitePlace K → I → Fin 2 → Fin (N+1) → ℚ) (u : InfinitePlace K → Fin N → ℚ)
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
local notation "S₀" => system196 d ι₀ (embedding196 K)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 9800000
set_option maxRecDepth 29000

open Finset

variable (hq : ∀ v k i j, 0 < q v k i j) (hu : ∀ v j, |u v j| < 1)
local notation "W[" v "]" => (fun k => frame465 (q v k) (u v) Ω (hq v k) (hu v))
local notation "R[" v "]" => (fun (i : Fin 2 × I) j => (q v (Prod.snd i) (Prod.fst i) j:ℝ))
local notation "T[" v "]" => (fun j => (height465 (u v j):ℝ))

local notation "L[" v "]" => shuffle565 P (e v)
local notation "A[" v "," k "]" => sub521 L[v] k
local notation "C[" v "," a "]" => center535 L[v] a

def change573 (H M κ α η : ℝ) (n b : ℕ) (v : InfinitePlace K) : ℝ :=
  let Y := P.rig ι₀ 1 H true b
  let V := fun k => packet444 A[v,k] b (mirror446 ι₀ v.embedding) (W[v] k)
  let z := grid571 P (e v) b C[v,α] R[v] T[v] κ M H α η
  amount404 Y.trial (fun i : D => Y.trial.site i) (unitSet302 (noise298 P b))
      (line572 P (e v) ι₀ b H n V) (S₀).arena z (S₀).cold -
    Y.cold S₀ (wt (P.score 1 H 0 0) b)

def total573 (b : ℕ) (ε δ κ : ℝ) (g : InfinitePlace K → ℝ) :=
  (𝔼 φ : K →+* ℂ, (κ/b) * budget546 L[InfinitePlace.mk φ] q u b ε δ (InfinitePlace.mk φ)) +
    𝔼 φ : K →+* ℂ, g (InfinitePlace.mk φ)

variable [DecidableEq I]


theorem actual573 (κ α : ℝ)
    (hp : ∀ v k s, (WindowPrice.Mux.win L[v] (partner431 s,k)).cut.I ≤ (WindowPrice.Mux.win L[v] (s,k)).cut.J) (hd : ∀ v k s, (WindowPrice.Mux.win L[v] (s,k)).d = 1)
    {ε δ : ℝ} (he : 0 < ε) (hd' : 0 < δ) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ H : ℝ in atTop,
      ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, 0 < b → ∀ η : ℝ, 0 ≤ η →
      ∀ᶠ t : ℕ in atTop, certificate298 P d (some t) H b α η κ
        (total573 P e q u b ε δ κ (change573 P d e q u hq hu H M κ α η n b)) := by
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  choose r h₀ hr hh using fun v k => simultaneous465 (q v k) (u v) (hq v k) (hu v) Ω
  have h := fun v : InfinitePlace K =>
    uniform563 L[v] S₀ κ α W[v] R[v] T[v] (r:=r v) (h₀ v) (hr v)
      (fun τ k => hh v k τ) (hp v) (hd v) he hd'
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
  let z := fun v : InfinitePlace K => grid571 P (e v) b C[v,α] R[v] T[v] κ M H α η
  let V := fun (v : InfinitePlace K) k => packet444 A[v,k] b (mirror446 ι₀ v.embedding) (W[v] k)
  let y := fun v => y404 (unitSet302 (noise298 P b))
    (line572 P (e v) ι₀ b H n (V v)) (S₀).arena (z v)
  let B := fun v => ∑ i : D, (Leg.power (S₀).cold.lab (y v i)).atSite (Y.trial.site i)
  choose Q hQ using fun v => hH v n (hn v) b hb η hη
  refine descend562 (Λ:=fun _ => cycle466 m N) P d b H α η κ M
    (fun v => shift571 P (e v) b C[v,α] R[v] T[v])
    (fun v => noise571 P (e v) b C[v,α] R[v] T[v])
    (fun v => budget546 L[v] q u b ε δ v)
    (fun v j => phases526 L[v] (b:ℝ) w j ∘ (rename565 P (e v) (b:ℝ)).symm)
    (fun v j l => legal526 L[v] b w j hw.pow_eq_one _)
    (fun v => move567 P (e v) b (Q v v))
    (fun v => zero567 P (e v) b (Q v v) (hQ v v).1) B ?_ ?_
  · intro v
    let t := (S₀).arena.x (z v)
    let t' := t ∘ Option.map (rename565 P (e v) (b:ℝ))
    have hv : ∀ o, (S₀).cold.av (t' o) =
        Real.exp (-grid522 L[v] b C[v,α] R[v] T[v] κ M H α η o) := by
      intro o
      rw [gridMap571]
      exact (S₀).generic_cold.av_x (z v) _
    obtain ⟨hy,hc⟩ := (hQ v v).2.1 t' hv
    let u' := fun i x => ev331 (noise298 L[v] b) (S₀).arena.emb t'
      (line537 L[v] b ι₀ H n (V v) i x)
    have ey : y v = fun i x => u' ((e v).symm i) (assign565 P (e v) b x) :=
      funext fun i => funext fun x => read572 P (e v) ι₀ b H n (V v) (S₀).arena (z v) i x
    unfold B
    rw [ey]
    exact finite570 P (e v) b ι₀ H S₀ (up (WindowPrice.Mux.height 1 H)) (Q v v) t u' hy hc
  · intro v τ hv z' hz
    apply shell570 P (e v) b ι₀ H (Q v v) τ (phases526 (m:=m) L[v] b w) z'
    have hs := shell571 P (e v) b C[v,α] R[v] T[v] α M z' hz
    obtain ⟨g,hg,hc',hm'⟩ := (hQ v v).2.2 τ hv
      (z' ∘ Option.map (rename565 P (e v) (b:ℝ))) hs
    refine ⟨g,hg,?_,hm'⟩
    have heq : (∑ k, mean468 A[v,k] τ ι₀ (W[v] k)) = mean546 L[v] q u v := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [restrict474]
      exact invariant474 _ _ _ _ _ (hv.symm.trans (InfinitePlace.mk_embedding v).symm)
    rw [rate535,heq] at hc'
    exact hc'


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.change573
#print axioms Erdos366.Skeleton.Neutral.total573
#print axioms Erdos366.Skeleton.Neutral.actual573
