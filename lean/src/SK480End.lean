import SK480Real
import SK479End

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

open Asymptotic WindowPrice Finset

def rational480 (q : Fin 2 → Fin (N+1) → ℚ) (u : Fin N → ℚ) : Charts480 N :=
  (fun i j => (q i j:ℝ), fun j => (u j:ℝ))

omit [IsGalois ℚ K] [Nonempty X] in
theorem exact480 (κ α : ℝ) :
    value480 P (rational480 q u) κ (center469 P α) = principal478 P q u κ α 0 0 := by
  have hh (a : ℚ) : high480 a = (height465 a : ℝ) := by
    simp [high480,height465]
  have hc (a : ℚ) : mix480 a = (tangent465 a : ℝ) := by
    simp [mix480,tangent465]
  simp only [value480,principal478,rational480,row480,factor480,hh,hc,base474,
    scale474,Complex.ofReal_ratCast,add_zero,one_mul]

theorem approx480 (s : Charts480 N) (hs : ∀ i j, 0 < s.1 i j) (ht : ∀ j, |s.2 j| < 1) :
    ∃ (Q : ℕ → Fin 2 → Fin (N+1) → ℚ) (U : ℕ → Fin N → ℚ),
      (∀ᶠ n in atTop, (∀ i j, 0 < Q n i j) ∧ ∀ j, |U n j| < 1) ∧
      Tendsto (fun n => rational480 (Q n) (U n)) atTop (𝓝 s) := by
  choose a _ _ ha using fun i j => Real.exists_seq_rat_strictAnti_tendsto (s.1 i j)
  choose b _ _ hb using fun j => Real.exists_seq_rat_strictAnti_tendsto (s.2 j)
  refine ⟨fun n i j => a i j n,fun n j => b j n,?_,?_⟩
  · refine Eventually.and (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)
      (eventually_all.mpr fun j => ?_)
    · filter_upwards [(ha i j).eventually (lt_mem_nhds (hs i j))] with n hn
      exact_mod_cast (show (0:ℝ) < a i j n from hn)
    · filter_upwards [(hb j).abs.eventually (gt_mem_nhds (ht j))] with n hn
      exact_mod_cast (show |(b j n:ℝ)| < 1 from hn)
  · exact (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ha i j).prodMk_nhds
      (tendsto_pi_nhds.mpr fun j => hb j)

theorem real480 (Z : Gauss.Zoom S₀) (v₀ : FinPlace K)
    (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ) (α : ℝ)
    (hp : ∀ s, (P.win (partner431 s)).cut.I ≤ (P.win s).cut.J)
    (hs : ∀ s, P.start s < P.start (partner431 s) + 1) (hd : ∀ s, (P.win s).d = 1)
    (s : Charts480 N) (hs₁ : ∀ i j, 0 < s.1 i j) (hs₂ : ∀ j, |s.2 j| < 1) :
    (∑ v ∈ V, v.place.weight * (P.cost (Z.coldLab v₀) 0 -
      Z.mean v κ (fun z => P.cost (Z.thermalLab hk z) 0))) ≤
      value480 P s κ (center469 P α) + κ * ∑ i, P.weight i * lossRate α := by
  obtain ⟨Q,U,hgood,hlim⟩ := approx480 s hs₁ hs₂
  have h := (valuecont480 P s hs₁ hs₂ κ (center469 P α)).tendsto.comp hlim
  refine ge_of_tendsto (h.add_const (κ * ∑ i, P.weight i * lossRate α)) ?_
  filter_upwards [hgood] with n hn
  exact (paired479 P d (Q n) (U n) hn.1 hn.2 Z v₀ V hk α hp hs hd).trans_eq
    (congrArg (fun x => x + κ * ∑ i, P.weight i * lossRate α)
      (exact480 P (Q n) (U n) κ α).symm)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rational480
#print axioms Erdos366.Skeleton.Neutral.exact480
#print axioms Erdos366.Skeleton.Neutral.approx480
#print axioms Erdos366.Skeleton.Neutral.real480
