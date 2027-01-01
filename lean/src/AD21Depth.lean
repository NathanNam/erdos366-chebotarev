import AD21Subtract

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

def Available {p' : Nat.Primes} (A : Family p' β) (q : β → ℕ) (H : ℝ) (L d : ℕ) : Prop :=
  0 < L ∧ FitsAt A q H L d ∧
  ∃ R : ℝ, (p'.val:ℝ) ≤ R ∧ Cells.support A ⊆ Iic R ∧ Ready A q (R*H) L d

theorem available {p' : Nat.Primes} (A : Family p' β) :
    ∃ l : ℕ, 0 < l ∧ ∀ L ≥ l, ∃ r : ℕ, L < r ∧ ∀ d ≥ r, Available A q H L d := by
  obtain ⟨l,hl,h₁⟩ := Cells.thresholds A q H
  obtain ⟨k,_,h₂⟩ := scalar_precision q H A
  refine ⟨max l k,hl.trans_le (le_max_left ..),fun L hL => ?_⟩
  obtain ⟨hL,hK⟩ := max_le_iff.mp hL
  obtain ⟨u,hu,hr⟩ := h₁ L hL
  obtain ⟨w,_,hf⟩ := h₂ L hK
  refine ⟨max u w,hu.trans_le (le_max_left ..),fun d hd => ?_⟩
  obtain ⟨hu,hw⟩ := max_le_iff.mp hd
  exact ⟨hl.trans_le hL,hf d hw,hr d hu⟩

local notation "𝒥" => joint Z I A e g q L d b U H a
local notation "𝒯" => (Probe.tap (up (b+t)) : Probe Z.series I (fun _ => Fin m → ModO E (p^L)))

theorem exact_meet (hκ : 0 < κ) (hu : ∀ i, i ∈ U)
    (ht : 0 ≤ t) (hH : 0 < H) (hle : t ≤ H) (hd : Available A q H L d) :
    (𝒥 ⊓ 𝒯).cap (up b) =
      BProbe.scale Z.U I (truncPrice A e g q H a t - truncPrice A e g q H a 0) := by
  obtain ⟨hl,_,R,hr,hb,hf⟩ := hd
  exact meet_cost Z I A e g q L d b U H a t hκ hr hb hu ht hH hle hf hl

/-- The high-depth meet is stationary as a probe. The constant is
chosen before the precision, sector and scale. -/
theorem depth_stability (h : Free A (tag (v := v) e g) a) (ht : 0 ≤ t) :
    ∃ V : ℝ, t < V ∧ ∀ H : ℝ, V ≤ H → ∀ L d : ℕ, Available A q V L d →
    Available A q H L d → ∀ {κ : ℝ} (Z : ScaledModel v κ) (I : Sector), 0 < κ →
    ∀ (b : ℝ) (U : List β), (∀ i, i ∈ U) →
      joint Z I A e g q L d b U V a ⊓ Probe.tap (up (b+t)) =
      joint Z I A e g q L d b U H a ⊓ Probe.tap (up (b+t)) := by
  obtain ⟨V,hV,hc⟩ := price_cut A e g q a t h ht
  refine ⟨V,hV,?_⟩
  intro H hh L d hv hd κ Z I hκ b U hu
  have hv' := ht.trans_lt hV
  apply stable_meet Z I A e g q L d b U H a t hκ hd.2.1 hv'.le hh
  rw [exact_meet Z I A e g q L d b U V a t hκ hu ht hv' hV.le hv,
      exact_meet Z I A e g q L d b U H a t hκ hu ht (hv'.trans_le hh) (hV.le.trans hh) hd,
      hc V le_rfl,hc H hh]

end
end Erdos366.Depth
