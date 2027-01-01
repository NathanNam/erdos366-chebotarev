import AB20Order

namespace Erdos366.Prefix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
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
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val

open Erdos366.Scalar

/-- Spectral 8275. A scalar on the full chosen prime-power quotient preserves
the order-profile jet. The label list may be incomplete or have repetitions. -/
theorem stable_mul (hκ : 0 < κ) (hH : 0 ≤ H) (hf : FitsAt A q H L d)
    (y : ModO E (p^L)) :
    (jet Z I A e g q L d b U H).pull (up b) (fun _ => AddMonoidHom.mulLeft y) ≤
      jet Z I A e g q L d b U H := by
  obtain ⟨hd,J,n,hJ,hn,hL,hj,ht⟩ := hf
  unfold Erdos366.Scalar.jet
  induction U with
  | nil => rw [List.foldr_nil,Probe.pull_tap]
  | cons i U ih =>
    rw [List.foldr_cons,Probe.pull_sup]
    have high := ht i H hH le_rfl
    obtain ⟨t,ht,h⟩ := Scale.scalars Z I e (g i) b hκ hJ hn (hj i) hL hd (A.band i) high
    exact sup_le_sup ih (h.1 y)

theorem unit_mul (hκ : 0 < κ) (hH : 0 ≤ H) (hf : FitsAt A q H L d)
    (y : ModO E (p^L)) (hy : IsUnit y) :
    (jet Z I A e g q L d b U H).pull (up b) (fun _ => AddMonoidHom.mulLeft y) =
      jet Z I A e g q L d b U H := by
  obtain ⟨u,rfl⟩ := hy
  refine le_antisymm (stable_mul Z I A e g q L d b U H hκ hH hf _) ?_
  apply Probe.le_iff.mpr
  intro W x hx
  have h0 := (World.has_pull.mp hx).2
  have h1 := h0.mono (stable_mul Z I A e g q L d b U H hκ hH hf (↑u⁻¹))
  have h2 := (World.has_pull.mp h1).2
  change W.Has (Scalar.jet Z I A e g q L d b U H) (fun i w =>
    (↑u⁻¹ : ModO E (p^L)) * ((u:ModO E (p^L)) * x i w)) at h2
  simpa only [← mul_assoc,Units.inv_mul,one_mul] using h2

theorem stable_nat (hκ : 0 < κ) (hH : 0 ≤ H) (hf : FitsAt A q H L d) :
    (jet Z I A e g q L d b U H).pull (up b) (times (fun _ => ModO E (p^L)) P) ≤
      jet Z I A e g q L d b U H := by
  have he : (fun _ : Z.ι => AddMonoidHom.mulLeft (P:ModO E (p^L))) =
      times (fun _ => ModO E (p^L)) P := by
    funext i
    ext x
    change (P:ModO E (p^L))*x = P • x
    rw [nsmul_eq_mul]
  rw [← he]
  exact stable_mul Z I A e g q L d b U H hκ hH hf _

variable {m : ℕ} [NeZero m]

theorem stable_mod (hm : p^L ∣ m) (hκ : 0 < κ) (hH : 0 ≤ H) (hf : FitsAt A q H L d) :
    (onMod Z I A e g q L d b U H hm).pull (up b) (times (fun _ => ModO E m) P) ≤
      onMod Z I A e g q L d b U H hm := by
  unfold onMod
  rw [times_natural]
  exact Probe.pull_mono _ (stable_nat Z I A e g q L d P b U H hκ hH hf)

theorem unit_mod (hm : p^L ∣ m) (hκ : 0 < κ) (hH : 0 ≤ H) (hf : FitsAt A q H L d)
    (hP : IsUnit (P:ModO E (p^L))) :
    (onMod Z I A e g q L d b U H hm).pull (up b) (times (fun _ => ModO E m) P) =
      onMod Z I A e g q L d b U H hm := by
  have he : (fun _ : Z.ι => AddMonoidHom.mulLeft (P:ModO E (p^L))) =
      times (fun _ => ModO E (p^L)) P := by
    funext i
    ext x
    change (P:ModO E (p^L))*x = P • x
    rw [nsmul_eq_mul]
  unfold onMod
  rw [times_natural,← he,unit_mul Z I A e g q L d b U H hκ hH hf _ hP]

end
end Erdos366.Prefix
