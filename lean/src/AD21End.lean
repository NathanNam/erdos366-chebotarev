import AD21Apply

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

variable (pos : β → Fin m) {α : Type} [Fintype α] (x : Fin m → α)

theorem digits_mono {c k : ℕ} (h : DigitBound A e g q t pos c) (hle : c ≤ k) :
    DigitBound A e g q t pos k := by
  intro H hH L d hf κ Z I hκ α f x hx b U hu s hs
  exact h H hH L d hf Z I hκ x hx b U hu s (hle.trans hs)

variable [Fintype β]

/-- One digit cutoff even when the embedding is allowed to vary.
The labels, as well as their assignment to the original inputs,
specify the finite family of order profiles. -/
theorem all_embeddings (h : Separate A g pos) (ht : 0 ≤ t) :
    ∃ k : ℕ, 0 < k ∧ ∀ e : E →+* ℂ_[v.resPrime], DigitBound A e g q t pos k := by
  classical
  choose c hc using fun e : E →+* ℂ_[v.resPrime] => ambient_digits A e g q t pos h ht
  let r := Finset.univ.sup c
  exact ⟨r+1,Nat.succ_pos _,fun e => digits_mono A e g q t pos (hc e).2
    ((Finset.le_sup (f := c) (Finset.mem_univ e)).trans (Nat.le_succ r))⟩

/-- First conclusion of Spectral 6.21 (8206–8213) and the subtraction at
8326–8332, for the actual readings defined by the finite pieces. The
constant comes before the embedding, model, depth, auxiliary coordinates,
moduli, flag and rows. No formula for the graph volume is assumed. -/
theorem first_conclusion (h : Separate A g pos) (ht : 0 ≤ t) :
    ∃ k : ℕ, 0 < k ∧ ∀ e : E →+* ℂ_[v.resPrime], Above A e g q t pos k := by
  obtain ⟨k,hk,hd⟩ := all_embeddings A g q t pos h ht
  exact ⟨k,hk,fun e => above_prefix A e g q t pos ht (hd e)⟩

end
end Erdos366.Depth
