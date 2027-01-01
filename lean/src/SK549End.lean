import SK504End
import SK521End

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
open Finset
local notation "A[" k "]" => sub521 P k

theorem approx549 (s : I → Fin 2 → Fin (N+1) → ℝ) (t : Fin N → ℝ)
    (hs : ∀ k i j, 0 < s k i j) (ht : ∀ j, |t j| < 1) :
    ∃ (Q : ℕ → I → Fin 2 → Fin (N+1) → ℚ) (U : ℕ → Fin N → ℚ),
      (∀ᶠ n in atTop, (∀ k i j, 0 < Q n k i j) ∧ ∀ j, |U n j| < 1) ∧
      ∀ k, Tendsto (fun n => rational480 (Q n k) (U n)) atTop (𝓝 (s k,t)) := by
  choose a _ _ ha using fun k i j => Real.exists_seq_rat_strictAnti_tendsto (s k i j)
  choose b _ _ hb using fun j => Real.exists_seq_rat_strictAnti_tendsto (t j)
  refine ⟨fun n k i j => a k i j n,fun n j => b j n,?_,?_⟩
  · refine Eventually.and (eventually_all.mpr fun k => eventually_all.mpr fun i =>
      eventually_all.mpr fun j => ?_) (eventually_all.mpr fun j => ?_)
    · filter_upwards [(ha k i j).eventually (lt_mem_nhds (hs k i j))] with n hn
      exact_mod_cast (show (0:ℝ) < a k i j n from hn)
    · filter_upwards [(hb j).abs.eventually (gt_mem_nhds (ht j))] with n hn
      exact_mod_cast (show |(b j n:ℝ)| < 1 from hn)
  · exact fun k => (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      ha k i j).prodMk_nhds (tendsto_pi_nhds.mpr fun j => hb j)

def sum549 (α : ℝ) (W : InfinitePlace K → I → Charts480 N) :=
  𝔼 φ : K →+* ℂ, ∑ k, local504 A[k] (W (InfinitePlace.mk φ) k) φ (center469 A[k] α)

omit [IsGalois ℚ K] [Nonempty X] in
theorem limit549 (α : ℝ) (W : InfinitePlace K → I → Charts480 N)
    (h₁ : ∀ v k i j, 0 < (W v k).1 i j)
    (h₂ : ∀ v k j, |(W v k).2 j| < 1)
    (Z : ℕ → InfinitePlace K → I → Charts480 N)
    (h : ∀ v k, Tendsto (fun n => Z n v k) atTop (𝓝 (W v k))) :
    Tendsto (fun n => sum549 P α (Z n)) atTop (𝓝 (sum549 P α W)) := by
  have hc (φ : K →+* ℂ) (k : I) :=
    (continuous504 A[k] _ (h₁ (InfinitePlace.mk φ) k) (h₂ _ k) φ (center469 A[k] α)).tendsto.comp
      (h (InfinitePlace.mk φ) k)
  simp only [sum549,expect_eq_sum_div_card]
  exact (tendsto_finsetSum univ fun φ _ =>
    tendsto_finsetSum univ fun k _ => hc φ k).div_const _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.approx549
#print axioms Erdos366.Skeleton.Neutral.sum549
#print axioms Erdos366.Skeleton.Neutral.limit549
