import SK548End
import SK549End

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

open WindowPrice

omit [IsGalois ℚ K] [NumberField K] [Nonempty X] in
theorem local550 (α : ℝ) (φ : K →+* ℂ) :
    (∑ k, local504 A[k] (rational480 (q (InfinitePlace.mk φ) k)
      (u (InfinitePlace.mk φ))) φ (center469 A[k] α)) =
      mean546 P q u (InfinitePlace.mk φ) - paid547 P q u α (InfinitePlace.mk φ) := by
  have hh (a : ℚ) : high480 a = (height465 a : ℝ) := by simp [high480,height465]
  have hc (a : ℚ) : mix480 a = (tangent465 a : ℝ) := by simp [mix480,tangent465]
  rw [paid547,split543,mean546,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [invariant474 A[k] _ _ (InfinitePlace.mk φ).embedding φ (InfinitePlace.mk_embedding _)]
  simp only [local504,rational480,row480,factor480,hh,hc,base474,
    scale474,Complex.ofReal_ratCast]
  all_goals rfl

omit [IsGalois ℚ K] [Nonempty X] in
theorem exact550 (κ α : ℝ) :
    κ * sum549 P α (fun v k => rational480 (q v k) (u v)) =
      principal547 P q u κ α 0 0 := by
  simp only [sum549,local550,principal547,add_zero,one_mul,mul_zero,
    expect_sub_distrib,← mul_expect,mul_sub]

theorem real550 (Z : Gauss.Zoom S₀) (v₀ : FinPlace K)
    (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ) (α : ℝ)
    (hp : ∀ s, (P.win (partner536 s)).cut.I ≤ (P.win s).cut.J)
    (hs : ∀ s, P.start s < P.start (partner536 s) + 1) (hd : ∀ s, (P.win s).d = 1)
    (s : InfinitePlace K → I → Fin 2 → Fin (N+1) → ℝ)
    (t : InfinitePlace K → Fin N → ℝ)
    (hs₁ : ∀ v k i j, 0 < s v k i j)
    (hs₂ : ∀ v j, |t v j| < 1) :
    (∑ v ∈ V, v.place.weight * (P.cost (Z.coldLab v₀) 0 -
      Z.mean v κ (fun z => P.cost (Z.thermalLab hk z) 0))) ≤
      κ * sum549 P α (fun v k => (s v k,t v)) +
        κ * ∑ i, P.weight i * lossRate α := by
  choose Q U hgood hlim using fun v => approx549 (s v) (t v) (hs₁ v) (hs₂ v)
  have h := limit549 P α (fun v k => (s v k,t v)) hs₁ (fun v _ => hs₂ v)
    (fun n v k => rational480 (Q v n k) (U v n)) hlim
  refine ge_of_tendsto ((h.const_mul κ).add_const (κ * ∑ i, P.weight i * lossRate α)) ?_
  filter_upwards [Filter.eventually_all.mpr hgood] with n hn
  have h₀ := paired548 P d (fun v => Q v n) (fun v => U v n) (fun v => (hn v).1)
    (fun v => (hn v).2) Z v₀ V hk α hp hs hd
  rw [← exact550] at h₀
  exact h₀

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.local550
#print axioms Erdos366.Skeleton.Neutral.exact550
#print axioms Erdos366.Skeleton.Neutral.real550
