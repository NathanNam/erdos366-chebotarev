import SK578End
import SK550End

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
  (p : InfinitePlace K → (Fin 2 × I) ≃ D)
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

local notation "L[" v "]" => shuffle565 P (p v)
local notation "A[" v "," k "]" => sub521 L[v] k
local notation "C[" v "," a "]" => center535 L[v] a

open Asymptotic WindowPrice
attribute [local instance] bose
def sum579 (α : ℝ) (W : InfinitePlace K → I → Charts480 N) :=
  𝔼 φ : K →+* ℂ, ∑ k, local504 A[InfinitePlace.mk φ,k] (W (InfinitePlace.mk φ) k) φ (center469 A[InfinitePlace.mk φ,k] α)

omit [IsGalois ℚ K] [Nonempty X] [Fintype D] in
theorem limit579 (α : ℝ) (W : InfinitePlace K → I → Charts480 N)
    (h₁ : ∀ v k i j, 0 < (W v k).1 i j)
    (h₂ : ∀ v k j, |(W v k).2 j| < 1)
    (Z : ℕ → InfinitePlace K → I → Charts480 N)
    (h : ∀ v k, Tendsto (fun n => Z n v k) atTop (𝓝 (W v k))) :
    Tendsto (fun n => sum579 P p α (Z n)) atTop (𝓝 (sum579 P p α W)) := by
  have hc (φ : K →+* ℂ) (k : I) :=
    (continuous504 A[InfinitePlace.mk φ,k] _ (h₁ (InfinitePlace.mk φ) k) (h₂ _ k) φ (center469 A[InfinitePlace.mk φ,k] α)).tendsto.comp
      (h (InfinitePlace.mk φ) k)
  simp only [sum579,expect_eq_sum_div_card]
  exact (tendsto_finsetSum univ fun φ _ =>
    tendsto_finsetSum univ fun k _ => hc φ k).div_const _

omit [IsGalois ℚ K] [Nonempty X] [Fintype D] in
theorem exact579 (κ α : ℝ) :
    κ * sum579 P p α (fun v k => rational480 (q v k) (u v)) =
      principal577 P p q u κ α 0 0 := by
  simp only [sum579,local550,principal577,add_zero,one_mul,mul_zero,
    expect_sub_distrib,← mul_expect,mul_sub]

theorem real579 (Z : Gauss.Zoom S₀) (v₀ : FinPlace K)
    (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ) (α : ℝ)
    (hp : ∀ v s, (Mux.win L[v] (partner536 s)).cut.I ≤ (Mux.win L[v] s).cut.J)
    (hs : ∀ v s, Mux.start L[v] s < Mux.start L[v] (partner536 s) + 1) (hd : ∀ s, (P.win s).d = 1)
    (s : InfinitePlace K → I → Fin 2 → Fin (N+1) → ℝ)
    (t : InfinitePlace K → Fin N → ℝ)
    (hs₁ : ∀ v k i j, 0 < s v k i j)
    (hs₂ : ∀ v j, |t v j| < 1) :
    (∑ v ∈ V, v.place.weight * (P.cost (Z.coldLab v₀) 0 -
      Z.mean v κ (fun z => P.cost (Z.thermalLab hk z) 0))) ≤
      κ * sum579 P p α (fun v k => (s v k,t v)) +
        κ * ∑ i, P.weight i * lossRate α := by
  choose Q U hgood hlim using fun v => approx549 (s v) (t v) (hs₁ v) (hs₂ v)
  have h := limit579 P p α (fun v k => (s v k,t v)) hs₁ (fun v _ => hs₂ v)
    (fun n v k => rational480 (Q v n k) (U v n)) hlim
  refine ge_of_tendsto ((h.const_mul κ).add_const (κ * ∑ i, P.weight i * lossRate α)) ?_
  filter_upwards [Filter.eventually_all.mpr hgood] with n hn
  have h₀ := paired578 P d p (fun v => Q v n) (fun v => U v n) (fun v => (hn v).1)
    (fun v => (hn v).2) Z v₀ V hk α hp hs hd
  rw [← exact579] at h₀
  exact h₀

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sum579
#print axioms Erdos366.Skeleton.Neutral.limit579
#print axioms Erdos366.Skeleton.Neutral.exact579
#print axioms Erdos366.Skeleton.Neutral.real579
