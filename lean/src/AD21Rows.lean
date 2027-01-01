import AC21Actual
import AB20End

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

def joint := rowRead Z I L d e g q a b (fun i => Cells.depth (A.active i) H) U

variable {V : ℝ}
local notation "𝒥" => joint Z I A e g q L d b U H a
local notation "𝒯" => (Probe.tap (up (b+t)) : Probe Z.series I (fun _ => Fin m → ModO E (p^L)))

theorem joint_floor : Probe.tap (up b) ≤ 𝒥 := by
  unfold joint rowRead
  induction U with
  | nil => simp only [List.foldr_nil,le_refl]
  | cons _ _ ih => exact ih.trans le_sup_left

theorem lower_fit (hfit : FitsAt A q H L d) (hle : V ≤ H) : FitsAt A q V L d := by
  obtain ⟨hd,J,n,hJ,hn,hL,hq,h⟩ := hfit
  exact ⟨hd,J,n,hJ,hn,hL,hq,fun i t h0 ht => h i t h0 (ht.trans hle)⟩

theorem joint_mono (hκ : 0 < κ) (hfit : FitsAt A q H L d) (hv : 0 ≤ V) (hle : V ≤ H) :
    joint Z I A e g q L d b U V a ≤ 𝒥 := by
  obtain ⟨hd,J,n,hJ,hn,hL,hq,h⟩ := hfit
  unfold joint rowRead
  induction U with
  | nil => simp only [List.foldr_nil,le_refl]
  | cons i l ih =>
    rw [List.foldr_cons,List.foldr_cons]
    refine sup_le_sup ih (Probe.pull_mono _ (smaller Z I e L d b (g i)
      hκ hJ hn (hq i) hL hd (A.band i) (h i H (hv.trans hle) le_rfl) (h i V hv hle) ?_))
    intro x
    by_cases hx : x ∈ A.active i
    · simpa only [Cells.depth,indicator_of_mem hx] using hle
    · simp only [Cells.depth,indicator_of_notMem hx,le_refl]

theorem stable_meet (hκ : 0 < κ) (hfit : FitsAt A q H L d) (hv : 0 ≤ V) (hle : V ≤ H)
    (hc : (joint Z I A e g q L d b U V a ⊓ 𝒯).cap (up b) = (𝒥 ⊓ 𝒯).cap (up b)) :
    joint Z I A e g q L d b U V a ⊓ 𝒯 = 𝒥 ⊓ 𝒯 :=
  Probe.eq_of_len (inf_le_inf_right _ (joint_mono Z I A e g q L d b U H a hκ hfit hv hle))
    (sub_left_inj.mp hc)

end
end Erdos366.Depth
