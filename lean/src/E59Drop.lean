import E59Scale
import E59WirePrice

namespace Erdos366.Empirical
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Erdos366.Prices.Torus
open Erdos366.Prices.Cut Erdos366.Prices.Approx NumberField
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Erdos366.Prices.Other
open Erdos366.Prices.LocalCost
open Erdos366.Prices

local notation "Qbar" => AlgebraicClosure ℚ
variable {K X D ν : Type} [Field K] 
variable {k : ℕ} {f : X → D} {a : Plane} {L : Layout Plane X} {s : Finset Plane}
variable {T : X → MvPolynomial ν K} {h : D → Fin (k+1)}
variable [Fintype X] {i : K →+* Qbar} {H : Family ν Qbar} {J : Family (Option ν) Qbar}
variable {w : ν → ℝ} {e t : ℝ}
variable [Fintype D] [NumberField K] {p : InfinitePlace K → Present K X ν}
variable {G : Functional circleWidth (trivAV Qbar)} {ρ : PairLaws Qbar}
variable {R : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar}


variable {A : Type} [Field A] {v : AbsoluteValue A ℝ}

def twoSite (P : PlanePrice v) (a b : Plane) (D : Type) [Fintype D] : ℝ :=
  P.real (Layout.wire a b D) (wire D A)

def projected (P : PlanePrice v) (a b : Plane) (h : D → Fin (k+1)) : ℝ :=
  P.real ((Layout.wire a b D).pow k) (slice Prod.fst k h (wire D A)) / k

theorem wire_drop [Nonempty D] (P : PlanePrice v) (a b : Plane) (hh : (wordsOf h).Nonempty) :
    twoSite P a b D - projected P a b h =
      dist a b * (Real.log (Fintype.card D) - Real.log (wordsOf h).card / k) := by
  unfold twoSite projected FlexPrice.real
  rw [priced_slice P a b hh,P.val_wire,Flat.Cap.width_pair,Nat.card_eq_fintype_card]
  simp only [WithBot.unbotD_coe]
  ring

omit [NumberField K] in
/-- The remaining price comparisons are separate. The unrestricted
standard body earns at least the same increment as its restricted version.
The two body conversions are required in opposite directions. -/
theorem price_deficit [Nonempty D] (P : PlanePrice v) (a b : Plane)
    (hb : Best i H L T w f k h e) {r C U V : ℝ}
    (hr : r ≤ dist a b) (he : e ≤ 1/r)
    (hinc : V - projected P a b h ≤ U - twoSite P a b D)
    (hbefore : U ≤ value i H L T w + C)
    (hafter : value i H (L.pow k) (slice f k h T) w / k ≤ V + C) :
    r * (Real.log (Fintype.card D) - Real.log (wordsOf h).card / k) ≤
      2*C + 1/r := by
  let d : D := Classical.arbitrary D
  have hpos := (show (0:ℝ) ≤ ((h d).val / (k:ℝ) - (Fintype.card D:ℝ)⁻¹)^2/4 by positivity).trans (hb.2.2.2.2.2 d)
  apply le_trans (mul_le_mul_of_nonneg_right hr hpos)
  rw [← wire_drop P a b hb.2.1]
  linarith only [he,hinc,hbefore,hafter,hb.2.2.2.2.1]


end
end Erdos366.Empirical
