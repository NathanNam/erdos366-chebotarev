import R59Fatou

namespace Erdos366.Rear
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I D K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {Z : I → Type} {B : I → Finset Plane} {k : ℕ} {h : D → Fin (k+1)}
variable {X Y : Type}
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Gauss
open Erdos366.Prices.Torus Erdos366.Prices.Other Erdos366.Prices.Laws
open Erdos366.Prices.LocalCost NumberField
local notation "Qbar" => AlgebraicClosure ℚ

variable {ν : Type} {S : D → X → MvPolynomial ν K} {i : K →+* Qbar}
variable {L : Layout Plane X} {H : Family ν Qbar} {w : ν → ℝ}
variable {e t r C : ℝ}
open Erdos366.Prices.Cut
variable [Fintype I] [Fintype D] [∀ i, Fintype (Z i)] [Fintype X]
open Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence.Arith.Gauge
variable [Nonempty D] [∀ i, Nonempty (Z i)] [NumberField K]
variable {J : Family (Option ν) Qbar} {ρ : PairLaws Qbar}
variable {R : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar}
variable {ht : 0 < t} {c : ℝ}
abbrev Losses (t : ℝ) := (∀ v : FinPlace ℚ, LocalPair Qbar v t → ℝ)


theorem all_events (i : K →+* Qbar) (u : FinPlace ℚ) :
    event i t u Finset.univ = Set.univ := by
  refine Set.eq_univ_of_forall fun q => ?_
  obtain ⟨w,hw,he⟩ := induced_place q i
  let z : PPlace K u.resPrime.val := ⟨w,congrArg Subtype.val hw⟩
  exact Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨Finset.mem_univ _,he⟩⟩

theorem all_places (hm : Marginals ρ) (i : K →+* Qbar) (f : Losses t)
    (hf : ∀ u, Integrable (f u) (induced ρ ht u : Measure (LocalPair Qbar u t))) (U : Finset (FinPlace ℚ)) :
    (∑ u ∈ U, ∫ q, f u q ∂(induced ρ ht u : Measure (LocalPair Qbar u t))) =
      wanted i ρ ht f U (fun _ => Finset.univ) := by
  refine Finset.sum_congr rfl fun u _ => ?_
  have h := (selected hm ht i u Finset.univ (f u) (hf u)).2
  rw [all_events,setIntegral_univ] at h
  exact h

def Conclusion (i : K →+* Qbar) (ρ : PairLaws Qbar) (ht : 0 < t) (f : Losses t) (c : ℝ) : Prop :=
  (∀ u, Integrable (f u) (induced ρ ht u : Measure (LocalPair Qbar u t))) ∧
  (∀ u, ∀ᵐ q ∂(induced ρ ht u : Measure (LocalPair Qbar u t)), 0 ≤ f u q) ∧
  Summable (fun u => ∫ q, f u q ∂(induced ρ ht u : Measure (LocalPair Qbar u t))) ∧
  (∑' u, ∫ q, f u q ∂(induced ρ ht u : Measure (LocalPair Qbar u t))) ≤ c ∧
  ∀ (U : Finset (FinPlace ℚ)) (V : ∀ u : FinPlace ℚ, Finset (PPlace K u.resPrime.val)), wanted i ρ ht f U V ≤ c

theorem conclude (hm : Marginals ρ) (i : K →+* Qbar) (f : Losses t)
    (hf : ∀ u, Integrable (f u) (induced ρ ht u : Measure (LocalPair Qbar u t)))
    (hn : ∀ u, ∀ᵐ q ∂(induced ρ ht u : Measure (LocalPair Qbar u t)), 0 ≤ f u q)
    (hb : ∀ U : Finset (FinPlace ℚ), (∑ u ∈ U, ∫ q, f u q ∂(induced ρ ht u : Measure (LocalPair Qbar u t))) ≤ c) :
    Conclusion i ρ ht f c := by
  have hp : 0 ≤ (fun u => ∫ q, f u q ∂(induced ρ ht u : Measure (LocalPair Qbar u t))) :=
    fun u => integral_nonneg_of_ae (hn u)
  have hs := summable_of_sum_le hp hb
  have hl := Real.tsum_le_of_sum_le hp hb
  refine ⟨hf,hn,hs,hl,fun U V => ?_⟩
  have he := select_events ht f hf hn hs U (fun u => event i t u (V u))
  refine le_trans (le_of_eq ?_) (he.trans hl)
  exact Finset.sum_congr rfl fun u _ => (selected hm ht i u (V u) (f u) (hf u)).2.symm

end
end Erdos366.Rear
