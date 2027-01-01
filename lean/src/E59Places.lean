import E59Apply
import E59Events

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


def selectedMass (I : Finset (FinPlace ℚ)) (V : ∀ u : FinPlace ℚ, Finset (PPlace K u.resPrime.val)) : ℝ :=
  ∑ u ∈ I, ∑ z ∈ V u, z.val.place.weight

def wanted (i : K →+* Qbar) (ρ : PairLaws Qbar) (ht : 0 < t)
    (U : ∀ u : FinPlace ℚ, LocalPair Qbar u t → ℝ)
    (I : Finset (FinPlace ℚ)) (V : ∀ u : FinPlace ℚ, Finset (PPlace K u.resPrime.val)) : ℝ :=
  ∑ u ∈ I, ∑ z ∈ V u, z.val.place.weight *
    ((∫ q in event i t u {z}, U u q ∂(induced ρ ht u : Measure (LocalPair Qbar u t))) /
      z.val.place.weight)

theorem places [Finite ν] (hm : Marginals ρ) (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ)
    (hB : Budget G ρ) (ht : 0 < t) (hH : IsGauss (planar G (trivAV_ultra Qbar)) H)
    (hR : ∀ v q, IsGauss q.price (R v q)) (hc : OneCut H J ρ ht R)
    (hf : L.At a f) (hk : 0 < k) (hn : T ≠ 0)
    (hb : Best i H L T w f k h e)
    (hint : ∀ x d, IsIntegral ℤ ((T x).coeff d))
    (hS : ∀ v, atOne (p v).S = T) (htorus : ∀ v, fibers f k h t v (p v))
    (I : Finset (FinPlace ℚ)) (V : ∀ u : FinPlace ℚ, Finset (PPlace K u.resPrime.val)) :
    wanted i ρ ht (polyLoss H R L (MvPolynomial.map i ∘ T) w) I V ≤
      mean (costs i H J L T w p t) + e * (selectedMass I V + mean (mass p)) := by
  let U := polyLoss H R L (MvPolynomial.map i ∘ T) w
  have hreg := (regular hi hd hB ht hH hR i L hn hint w).1
  have hx (u : FinPlace ℚ) := selected hm ht i u (V u) (U u) (hreg u)
  have hy := ordinary hi hd hB ht hH hR hc hf hk hn hb hint hS htorus I
    (fun u => event i t u (V u))
  dsimp only at hy
  have hmass : (∑ u ∈ I, (induced ρ ht u : Measure (LocalPair Qbar u t)).real
      (event i t u (V u))) = selectedMass I V := Finset.sum_congr rfl fun u _ => (hx u).1
  rw [hmass] at hy
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun u _ => (hx u).2.symm)) hy


end
end Erdos366.Empirical
