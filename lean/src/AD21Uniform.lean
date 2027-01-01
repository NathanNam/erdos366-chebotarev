import AD21Kill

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
/-- A finite number of digits at the original precision. Only the temporary
comparison uses a higher precision and a larger root index. -/
theorem uniform_digits (h : Free A (tag (v := v) e g) a) (ht : 0 ≤ t) :
    ∃ k : ℕ, 0 < k ∧ ∀ H : ℝ, 0 ≤ H → ∀ L d : ℕ, FitsAt A q H L d →
    ∀ {κ : ℝ} (Z : ScaledModel v κ) (I : Sector), 0 < κ →
    ∀ (b : ℝ) (U : List β), (∀ i, i ∈ U) → ∀ s ≥ k, Dead Z I A e g q L d b U H a t s := by
  obtain ⟨k,hk,hf⟩ := eventual_kill A e g q a t h ht
  refine ⟨k,hk,?_⟩
  intro H hH L d hf' κ Z I hκ b U hu s hs
  obtain ⟨l,_,hl⟩ := hf H hH
  obtain ⟨r,_,hr⟩ := hl (max L l) (le_max_right ..)
  have he := hr (max r (max L l + d)) (le_max_left ..) Z I hκ b U hu s hs
  exact descend Z I A e g q (max L l) (max r (max L l + d)) b U H a t
    (le_max_left ..) s ht hH hκ hf' (le_max_right ..) he

end
end Erdos366.Depth
