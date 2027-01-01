import SK503End
import SK480End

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

open WindowPrice

def local504 (s : Charts480 N) (φ : K →+* ℂ) (C : Fin 2 → ℝ) :=
  (𝔼 a, row480 P s φ a) - ∑ i, charge439 P C s.1 (fun j => high480 (s.2 j)) i

omit [IsGalois ℚ K] [Nonempty X] [NumberField K] in
theorem continuous504 (s : Charts480 N) (hq : ∀ i j, 0 < s.1 i j) (hu : ∀ j, |s.2 j| < 1)
    (φ : K →+* ℂ) (C : Fin 2 → ℝ) : ContinuousAt (fun t => local504 P t φ C) s := by
  have hr := rowcont480 P s hq hu φ
  have ht := highcont480 s
  have hn (i j) := (hq i j).ne'
  have hm (j) := (highpos480 (hu j)).ne'
  simp only [local504,expect_eq_sum_div_card,charge439]
  fun_prop (disch := first | apply hn | apply hm | positivity)

omit [IsGalois ℚ K] [Nonempty X] in
theorem exact504 (κ α : ℝ) :
    κ * (𝔼 φ : K →+* ℂ, local504 P (rational480 (q (InfinitePlace.mk φ))
      (u (InfinitePlace.mk φ))) φ (center469 P α)) = principal502 P q u κ α 0 0 := by
  have hh (a : ℚ) : high480 a = (height465 a : ℝ) := by simp [high480,height465]
  have hc (a : ℚ) : mix480 a = (tangent465 a : ℝ) := by simp [mix480,tangent465]
  simp only [local504,principal502,localBase500,paid502,rational480,row480,factor480,
    hh,hc,base474,scale474,Complex.ofReal_ratCast,add_zero,one_mul,expect_sub_distrib,
    ← mul_expect,mul_sub]

theorem real504 (Z : Gauss.Zoom S₀) (v₀ : FinPlace K)
    (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ) (α : ℝ)
    (hp : ∀ s, (P.win (partner431 s)).cut.I ≤ (P.win s).cut.J)
    (hs : ∀ s, P.start s < P.start (partner431 s) + 1) (hd : ∀ s, (P.win s).d = 1)
    (s : InfinitePlace K → Charts480 N) (hs₁ : ∀ v i j, 0 < (s v).1 i j)
    (hs₂ : ∀ v j, |(s v).2 j| < 1) :
    (∑ v ∈ V, v.place.weight * (P.cost (Z.coldLab v₀) 0 -
      Z.mean v κ (fun z => P.cost (Z.thermalLab hk z) 0))) ≤
      κ * (𝔼 φ, local504 P (s (InfinitePlace.mk φ)) φ (center469 P α)) +
        κ * ∑ i, P.weight i * lossRate α := by
  choose Q U hgood hlim using fun v => approx480 (s v) (hs₁ v) (hs₂ v)
  let f := fun n φ => local504 P (rational480 (Q (InfinitePlace.mk φ) n)
    (U (InfinitePlace.mk φ) n)) φ (center469 P α)
  have hc (φ : K →+* ℂ) := (continuous504 P _ (hs₁ (InfinitePlace.mk φ))
    (hs₂ _) φ (center469 P α)).tendsto.comp (hlim (InfinitePlace.mk φ))
  have h : Tendsto (fun n => 𝔼 φ, f n φ) atTop
      (𝓝 (𝔼 φ, local504 P (s (InfinitePlace.mk φ)) φ (center469 P α))) := by
    simp only [expect_eq_sum_div_card]
    exact (tendsto_finsetSum univ fun φ _ => hc φ).div_const _
  refine ge_of_tendsto ((h.const_mul κ).add_const (κ * ∑ i, P.weight i * lossRate α)) ?_
  filter_upwards [Filter.eventually_all.mpr hgood] with n hn
  have h₀ := paired503 P d (fun v => Q v n) (fun v => U v n) (fun v => (hn v).1)
    (fun v => (hn v).2) Z v₀ V hk α hp hs hd
  rw [← exact504] at h₀
  exact h₀

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.local504
#print axioms Erdos366.Skeleton.Neutral.continuous504
#print axioms Erdos366.Skeleton.Neutral.exact504
#print axioms Erdos366.Skeleton.Neutral.real504
