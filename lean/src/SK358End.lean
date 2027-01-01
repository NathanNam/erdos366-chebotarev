import SK358Line
import SK358Rate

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station Finset
set_option maxHeartbeats 2700000
variable {M k r j Z : ℕ} {I J : Type} {X u v : ℝ} (T : Slots E M) (g : Aut E)

variable (U : S → S → Prop) (w : S → S → ℕ) (τ : E →ₐ[ℚ] ℂ) {B : ℕ}

omit [IsGalois ℚ E] in
theorem scale358 {H A : ℝ} {m : ℕ} (D Q : Inputs x y P S L n)
    (hw : ∀ b i, w b i ≤ B) (he : Q.flag.old = mix354 U w ∘ D.flag.old)
    (hc : 1 + (Fintype.card S:ℝ)*(B:ℝ) ≤ A * (n:ℝ)^2)
    (hD : D.HS2 τ ≤ (H * (n:ℝ)^m)^2) :
    Q.HS2 τ ≤ (A * H * (n:ℝ)^(m+2))^2 := by
  have hd : 0 ≤ D.HS2 τ := sum_nonneg fun _ _ => sum_nonneg fun i _ =>
    div_nonneg (sq_nonneg _) (coordWeight_pos i).le
  refine (hs358 U w τ D Q hw he).trans ?_
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hc 2) hD hd (sq_nonneg _)).trans_eq ?_
  rw [pow_add]
  ring

local notation "U[" n "," j "," k "]" => Remaining (Supply T n j) (Move E n j) k

theorem polynomial358 {H : ℝ} {m : ℕ} (hn : 0 < n) (hj : 0 < j) (hk : 0 < k)
    (D Q : Inputs x y P U[n,j,k] L n)
    (U : U[n,j,k] → U[n,j,k] → Prop) (v : U[n,j,k] → U[n,j,k] → ℕ)
    (hw : ∀ b i, v b i ≤ 2 * rate353 E M * n)
    (he : Q.flag.old = mix354 U v ∘ D.flag.old)
    (hD : ∀ τ, D.HS2 τ ≤ (H * (n:ℝ)^m)^2) :
    ∀ τ, Q.HS2 τ ≤ (size358 E M j k * H * (n:ℝ)^(m+2))^2 :=
  fun σ => scale358 U v σ D Q hw he (multiplier358 T hn hj hk) (hD σ)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scale358
#print axioms Erdos366.Skeleton.Neutral.polynomial358
