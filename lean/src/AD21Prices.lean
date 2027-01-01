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

variable [Fintype β]
def truncPrice :=
  ∫ u in Cells.base v.resPrime, Cells.truncation A (tag (v := v) e g) q a
    (LinearEquiv.refl _ _) (fun _ => t) 1 H u / u^2

def flatPrice (h : Free A (tag (v := v) e g) a) :=
  ∫ u in Cells.base v.resPrime,
    Transport.cost (data A (tag (v := v) e g) q a h) (LinearEquiv.refl _ _) (fun _ => t) u / u^2

theorem fixed_price (h : Free A (tag (v := v) e g) a) (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, C < H →
      truncPrice A e g q H a t = flatPrice A e g q a t h := by
  obtain ⟨C,hC,hs⟩ := original_stabilization A (tag (v := v) e g) q a
    (LinearEquiv.refl _ _) (fun _ => t) h (fun _ => ht)
  refine ⟨C,hC,fun H hH => ?_⟩
  have h1 := hs 1 one_pos H (by simpa using hH)
  simp only [Nat.cast_one,norm_one,Real.log_one,neg_zero,zero_mul,add_zero] at h1
  exact h1

/-- The comparison depth is fixed before the alphabet precision, root,
sector or limiting realization. -/
theorem price_cut (h : Free A (tag (v := v) e g) a) (ht : 0 ≤ t) :
    ∃ V : ℝ, t < V ∧ ∀ H : ℝ, V ≤ H →
      truncPrice A e g q H a t - truncPrice A e g q H a 0 =
      flatPrice A e g q a t h - flatPrice A e g q a 0 h := by
  obtain ⟨C,_,hc⟩ := fixed_price A e g q a t h ht
  obtain ⟨D,_,hd⟩ := fixed_price A e g q a 0 h le_rfl
  obtain ⟨V,hV⟩ := exists_gt (max t (max C D))
  obtain ⟨ht,hc',hd'⟩ := (max_lt_iff.mp hV).imp_right max_lt_iff.mp
  exact ⟨V,ht,fun H hv => congrArg₂ (· - ·) (hc H (hc'.trans_le hv)) (hd H (hd'.trans_le hv))⟩

end
end Erdos366.Depth
