import E59Amount
import E59Restore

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


theorem restore_mean (hf : L.At a f) (hk : 0 < k) (hn : T ≠ 0)
    (hb : Best i H L T w f k h e)
    (hS : ∀ v, atOne (p v).S = T) (J : Family (Option ν) Qbar) (t : ℝ) :
    mean (costs i H J (L.pow k) (slice f k h T) w (fun v => powered f k h (p v)) t) / k ≤
      mean (costs i H J L T w p t) + mean (mass p) * e := by
  rw [div_le_iff₀' (Nat.cast_pos.mpr hk)]
  unfold LocalCost.mean
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_assoc (Place.inf v).weight _ e,← mul_add,mul_left_comm (k:ℝ)]
  exact mul_le_mul_of_nonneg_left (amount_le hf hk hn hb (hS v) J t) (Place.inf v).weight_pos.le

/-- Spectral 4655–4660 at fixed ordinary layout. The error charged for
restoring the original value depends on event mass, not a prime count. -/
theorem ordinary [Finite ν] (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ)
    (hB : Budget G ρ) (ht : 0 < t) (hH : IsGauss (planar G (trivAV_ultra Qbar)) H)
    (hR : ∀ v q, IsGauss q.price (R v q)) (hc : OneCut H J ρ ht R)
    (hf : L.At a f) (hk : 0 < k) (hn : T ≠ 0)
    (hb : Best i H L T w f k h e)
    (hint : ∀ x d, IsIntegral ℤ ((T x).coeff d))
    (hS : ∀ v, atOne (p v).S = T) (htorus : ∀ v, fibers f k h t v (p v))
    (I : Finset (FinPlace ℚ)) (E : ∀ v, Set (LocalPair Qbar v t)) :
    let U := polyLoss H R L (MvPolynomial.map i ∘ T) w
    (∑ u ∈ I, ∫ q in E u, U u q ∂(induced ρ ht u : Measure (LocalPair Qbar u t))) ≤
      mean (costs i H J L T w p t) +
        e * ((∑ u ∈ I, (induced ρ ht u : Measure (LocalPair Qbar u t)).real (E u)) +
          mean (mass p)) := by
  intro U
  have hv := fun v => admissible_slice hk (hS v) (htorus v)
  obtain ⟨hg,_,_,_,hsel⟩ := hc i (L.pow k) (slice f k h T) hb.1
    (integral_slice hint f k h) w (fun v => powered f k h (p v)) hv
  have hreg := (regular hi hd hB ht hH hR i L hn hint w).1
  refine (restore ht I E U _ hreg hg hk (e := e)
    (fun v q => loss_le hf hk hn hb (R v q)) (hsel I E)).trans ?_
  have h := restore_mean hf hk hn hb hS J t
  refine (add_le_add_left h _).trans_eq ?_
  ring

end
end Erdos366.Empirical
