import AD21Depth
import AD21Kernel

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

def Dead (s : ℕ) : Prop :=
  (joint Z I A e g q L d b U H a ⊓ Probe.tap (up (b+t))).pull (up b)
    (times (fun _ => Fin m → ModO E (p^L)) (p^s)) ≤ Probe.tap (up b)

variable [Fintype β]
theorem eventual_kill (h : Free A (tag (v := v) e g) a) (ht : 0 ≤ t) :
    ∃ k : ℕ, 0 < k ∧ ∀ H : ℝ, 0 ≤ H →
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ L ≥ L₀, ∃ d₀ : ℕ, L < d₀ ∧ ∀ d ≥ d₀,
    ∀ {κ : ℝ} (Z : ScaledModel v κ) (I : Sector), 0 < κ →
    ∀ (b : ℝ) (U : List β), (∀ i, i ∈ U) → ∀ s ≥ k, Dead Z I A e g q L d b U H a t s := by
  obtain ⟨V,hV,hcut⟩ := depth_stability A e g q a t h ht
  obtain ⟨k,hk,hf⟩ := available q V A
  obtain ⟨r,_,hr⟩ := hf k le_rfl
  refine ⟨k,hk,fun H hH => ?_⟩
  obtain ⟨n,_,hn⟩ := available q H A
  refine ⟨max k n,hk.trans_le (le_max_left ..),fun L hL => ?_⟩
  obtain ⟨hl,hn'⟩ := max_le_iff.mp hL
  obtain ⟨u,hu,hv⟩ := hf L hl
  obtain ⟨w,_,hw⟩ := hn L hn'
  refine ⟨max u (max w (L+r)),hu.trans_le (le_max_left ..),?_⟩
  intro d hd κ Z I hκ b U hU s hs
  obtain ⟨hu',hw',hr'⟩ := (max_le_iff.mp hd).imp_right max_le_iff.mp
  have hv' := hv d hu'
  have bound : joint Z I A e g q L d b U H a ⊓ Probe.tap (up (b+t)) ≤
      joint Z I A e g q L d b U V a := by
    rcases le_total V H with hh|hh
    · rw [← hcut H hh L d hv' (hw d hw') Z I hκ b U hU]
      exact inf_le_left
    · exact inf_le_of_left_le (joint_mono Z I A e g q L d b U V a hκ hv'.2.1 hH hh)
  rw [← joint_lift Z I A e g q L d b U V a hl hκ (hr r le_rfl).2.1
    (ht.trans hV.le) hr'] at bound
  exact (Probe.pull_mono _ bound).trans (multiple_kills Z I L b hl s hs _)

end
end Erdos366.Depth
