import AD21Lift

namespace Erdos366.Depth
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
open Erdos366.Cells
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type} {m : ℕ}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val
open Erdos366.Scalar
variable (a : β → Fin m → 𝓞 E) (t : ℝ)

variable {l r : ℕ} (hL : l ≤ L)
local notation "πₗ" => Prefix.coord (Fin m) (Prefix.red E (pow_dvd_pow p hL))
local notation "Xₗ" => (Fin m → ModO E (p^l))
local notation "Xₕ" => (Fin m → ModO E (p^L))

omit [IsGalois ℚ E] in
/-- Restricting a reading from a fixed quotient makes it insensitive
to all integer multiples of the order of that quotient. -/
theorem multiple_kills (s : ℕ) (hs : l ≤ s)
    (J : Probe Z.series I (fun _ => Xₗ)) :
    (J.pull (up b) (fun _ => πₗ)).pull (up b) (times (fun _ => Xₕ) (p^s)) ≤
      Probe.tap (up b) := by
  refine Probe.le_iff.mpr fun _ x hx => World.has_pull.mpr ⟨hx,World.has_pull.mpr
    ⟨hx.post_tap (fun _ z => p^s • z),?_⟩⟩
  refine World.has_zero.congr (Eventually.of_forall fun i => funext fun w => funext fun j => ?_)
  change 0 = Prefix.red E (pow_dvd_pow p hL) (p^s • x i w j)
  rw [map_nsmul,← Nat.sub_add_cancel hs,pow_add,mul_smul,ModO.smul_self,smul_zero]

include hL in
/-- A comparison can be made at a higher precision and pulled back
to the requested one. The root allowance here is only for the comparison. -/
theorem descend (s : ℕ) (ht : 0 ≤ t) (hH : 0 ≤ H) (hκ : 0 < κ)
    (hf : FitsAt A q H l r) (hd : L+r ≤ d)
    (he : (joint Z I A e g q L d b U H a ⊓ Probe.tap (up (b+t))).pull (up b)
      (times (fun _ => Xₕ) (p^s)) ≤ Probe.tap (up b)) :
    (joint Z I A e g q l r b U H a ⊓ Probe.tap (up (b+t))).pull (up b)
      (times (fun _ => Xₗ) (p^s)) ≤ Probe.tap (up b) := by
  have h : ∀ z ∈ I, temp z (up b) ≤ temp z (up (b+t)) := by simp [ht]
  rw [← joint_lift Z I A e g q L d b U H a hL hκ hf hH hd,
    Prefix.meet_reduction (up b) (up (b+t)) (pow_dvd_pow p hL) _ h
      (joint_floor Z I A e g q l r b U H a),times_natural] at he
  apply Prefix.reflect_surj (up b) πₗ
    (Prefix.coord_onto _ _ (OAI.NumberTheory.Beal.Jets.surj_reduce (pow_dvd_pow p hL)))
    (Probe.tap_le_pull _ _ _) le_rfl
  rwa [Probe.pull_tap]

end
end Erdos366.Depth
