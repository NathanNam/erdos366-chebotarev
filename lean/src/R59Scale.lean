import R59Deficit
import R59Torus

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

/-- Fixed original data, arbitrary rear sites. C and E work simultaneously
for every scale, extra record and finite selection. -/
theorem finite_scale {ht : 0 < t} (hfix : Fixed H J ρ ht R)
    (i : K →+* Qbar) (L : Layout Plane X) (w : ν → ℝ) (hs : separated S)
    (hint : ∀ d x j, IsIntegral ℤ ((S d x).coeff j)) (b : Plane)
    (g : D ≃ (∀ i, Z i)) (p : InfinitePlace K → Present K (D × X) ν)
    (hS : ∀ v, atOne (p v).S = Function.uncurry S) (hu : ∀ v, Bounds t v (p v)) :
    ∃ C E : ℝ, 0 ≤ C ∧ ∀ (r : ℝ), 0 < r → ∀ (a : Plane), r ≤ dist a b →
    ∀ (B : I → Finset Plane) (U : Finset (FinPlace ℚ)) (V : ∀ u : FinPlace ℚ, Finset (PPlace K u.resPrime.val)),
      wanted i ρ ht
        (polyLoss H R (arrange a L D Z B) (MvPolynomial.map i ∘ attach g B S) w) U V ≤
      mean (costs i H J (arrange a L D Z B) (attach g B S) w
        (fun v => bodyState g B (p v)) t) + t * spread C r * E +
        1/r * (selectedMass U V + mean (mass p)) := by
  obtain ⟨C,hC,hc⟩ := deficit (Z := Z) i H w L hs b
  choose E hE using fun v => bounded (hu v)
  refine ⟨C,mean E,hC,?_⟩
  intro r hr a hd B U V
  let F := arrange a L D Z B
  let s := insert a F.finite_supp.toFinset
  have hL : F.supp ⊆ s := by
    intro x hx
    exact Finset.mem_insert_of_mem (Set.Finite.mem_toFinset _ |>.mpr hx)
  obtain ⟨k,h,hk,he,hb,ha⟩ := at_scale hfix i (attached_readable a L D Z B)
    (attached_ne g B hs) (integral_attach hint g B) w (s := s)
    (Finset.insert_nonempty _ _) hL hr
  exact ha C (hc a g B hk hd he hb) (fun v => bodyState g B (p v)) E
    (fun v => at_one g B (p v) (hS v)) (fun v => hE v g B) U V

end
end Erdos366.Rear
