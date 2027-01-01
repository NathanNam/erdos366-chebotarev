import CM11Label
import OAI.NumberTheory.Beal.ScaledModel.ProfileClosure
namespace Erdos366.SplitDigits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
open scoped Classical
open Set Filter NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.BatchGate Erdos366.DigitPrice
attribute [local instance] Erdos366.Columns.library_profiles
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {Ω : World Z.series} {I : Sector}
local notation "p" => v.resPrime.val

/-- A coefficient in v costs no positive window height in this range.
Only the ramification index at v is used. -/
theorem drop (sp : Split E p) (hk : 0 ≤ κ) {z : 𝓞 E}
    (hz : z ∈ v.asIdeal) (hne : z ≠ 0) :
    κ * Real.log p ≤ κ * (- Real.log (v.abv z)) := by
  have hn : (z : E) ≠ 0 := by simpa
  have h : v.abv z ≤ ((p:ℝ))⁻¹ := by
    have hh := (v.mem_pow_iff z 1).mp (by rwa [pow_one])
    simpa only [FinPlace.step,(sp v rfl).1,Nat.cast_one,inv_one,Real.rpow_one,
      Nat.cast_ofNat,zpow_neg,zpow_one] using hh
  have a := Real.log_le_log (v.abv.pos hn) h
  rw [Real.log_inv] at a
  exact mul_le_mul_of_nonneg_left (by linarith) hk

/-- Finite letters let us expand a small local difference as a sum
of global constants times indicators known at the floor. -/
theorem small_error {A : Type} [Fintype A] {x : Ω.Val (fun _ => A)}
    (tx : Ω.Typed I x) (fx : Ω.At 0 x)
    (sp : Split E p) (hk : 0 ≤ κ) {f : ℝ → ℝ} (hf : Radial 0 f)
    (low : ∀ r, 0 < r → r * f r ≤ κ * Real.log p)
    (e : A → 𝓞 E) (he : ∀ a, e a ∈ v.asIdeal) :
    Z.RealizesProfile Ω (.full I) f (fun i w => e (x i w)) := by
  let b : A → Ω.Val (fun _ => 𝓞 E) :=
    fun a i w => if a = x i w then 1 else 0
  have hb (a : A) : Z.RealizesProfile Ω (.full I) (fun _ => 0) (b a) :=
    ScaledModel.RealizesProfile.of_nonpos
      (tx.map (fun _ y => if a = y then (1 : 𝓞 E) else 0))
      (fx.map (fun _ y => if a = y then (1 : 𝓞 E) else 0))
      (Radial.const 0) (fun _ _ => le_rfl)
  have hc (a : A) : Z.RealizesProfile Ω (.full I) f (e a • b a) := by
    apply (hb a).smul_boost (Radial.const 0) hf
    intro hn r hr _
    rw [zero_add, le_div_iff₀' hr]
    exact (low r hr).trans (drop sp hk (he a) hn)
  refine (ScaledModel.RealizesProfile.sum (s := Finset.univ)
    (x := fun a => e a • b a) (fun a _ => hc a)).congr (Eventually.of_forall fun i => ?_)
  funext w
  simp [Finset.sum_apply,b,smul_eq_mul]

end
end Erdos366.SplitDigits
