import IsolateHSExact
import IsolateHSLimit

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.LiftChain
open GainLink.Packet NumberField Finset Station
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {I J R K : Type} {k n : ℕ} [Field K] [NumberField K]

variable {b m M j : ℕ} {H : ℝ}

def factorHS (k b : ℕ) (H : ℝ) : ℝ :=
  Real.sqrt (1 + (2*(k:ℝ)+1) * H^2 + 2*(12*k+4)*b)

theorem factor_ge (k b : ℕ) (H : ℝ) : 1 ≤ factorHS k b H := by
  unfold factorHS
  apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
  have hp : 0 ≤ (2*(k:ℝ)+1)*H^2 := by positivity
  have hb : 0 ≤ 2*(12*(k:ℝ)+4)*b := by positivity
  linarith only [hp,hb]

theorem poly [Fintype I] [Fintype J] (k : ℕ) (hn : 1 ≤ n)
    (hc : Fintype.card I + Fintype.card J ≤ b*(n+1))
    {X : (K →ₐ[ℚ] ℂ) → I → Coord n J → ℂ} (τ : K →ₐ[ℚ] ℂ)
    (hx : Inputs.idealHS2 X τ ≤ (H * (n:ℝ)^m)^2) :
    Inputs.idealHS2 (fun ρ => expand k (X ρ)) τ <
      (factorHS k b H * (n:ℝ)^(max 1 m))^2 := by
  have hr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : (n:ℝ)^m ≤ (n:ℝ)^(max 1 m) :=
    pow_le_pow_right₀ hr (le_max_right _ _)
  have hn' : (n:ℝ) ≤ (n:ℝ)^(max 1 m) := by
    simpa only [pow_one] using pow_le_pow_right₀ hr (le_max_left 1 m)
  let N := (n:ℝ)^(max 1 m)
  have hN : 1 ≤ N := hr.trans hn'
  have hsq : (n:ℝ) ≤ N^2 := hn'.trans (by nlinarith only [hN])
  have hx' : Inputs.idealHS2 X τ ≤ H^2*N^2 := by
    rw [mul_pow] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2)
      (sq_nonneg _))
  have hcount : (Fintype.card I:ℝ) + Fintype.card J ≤ b*(2*N^2) := by
    have ht : (Fintype.card I:ℝ) + Fintype.card J ≤ b*((n:ℝ)+1) := by exact_mod_cast hc
    exact ht.trans (mul_le_mul_of_nonneg_left (by linarith only [hr,hsq]) (Nat.cast_nonneg _))
  refine (upper k X τ).trans_lt ?_
  unfold factorHS
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left hx' (show 0 ≤ 2*(k:ℝ)+1 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hcount (show 0 ≤ 12*(k:ℝ)+4 by positivity)
  have h3 : 0 < N^2 := by nlinarith only [hN]
  change _ < _ * N^2
  linarith only [h1,h2,h3]

open Exchange
theorem fixed_poly [IsGalois ℚ K] (T : Slots K M) (k : ℕ) (hn : 1 ≤ n) (hj : 1 ≤ j)
    {X : (K →ₐ[ℚ] ℂ) → Supply T n j → Coord n (Move K n j) → ℂ} (τ : K →ₐ[ℚ] ℂ)
    (hx : Inputs.idealHS2 X τ ≤ (H * (n:ℝ)^m)^2) :
    Inputs.idealHS2 (fun ρ => expand k (X ρ)) τ <
      (factorHS k (5*Module.finrank ℚ K*j) H * (n:ℝ)^(max 1 m))^2 :=
  poly k hn (Exchange.small T n hj) τ hx

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.LiftChain
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.LiftChain
#print axioms factor_ge
#print axioms poly
#print axioms fixed_poly
