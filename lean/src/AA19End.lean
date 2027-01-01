import AA19Capacity
import AA19Root
import AA19Stable
import AA19Lift

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
variable {p : Nat.Primes} {β γ : Type}
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
attribute [local instance] Erdos366.Columns.library_profiles
variable [Fintype β] [Fintype γ]
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {Z : ScaledModel v κ} {l d m : ℕ} (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (A : Family v.resPrime β) (c : ℝ → γ) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ) (a : β → Fin m → 𝓞 E)
    (P : ℕ) (M : Matrix (Fin m) (Fin m) (𝓞 E)) (F : Coordinates v.resPrime E m)
    (t : Cell A true γ → Fin m → Tilt v.resPrime) (x : Cell A true γ → Tilt v.resPrime)
local notation "Y" => (fun _ => Fin m → ModO E (v.resPrime.val ^ (l+1)))
variable (b : ℝ) (U : List β) (w : Fin m → ℝ) (H R : ℝ)

/-- The literal flag at precision L is any matrix representing the local
basis at that precision. F is the inverse coordinate transformation. -/
def RepresentsFlag (p : Nat.Primes) (F : Coordinates p E m) (L : ℕ)
    (M : Matrix (Fin m) (Fin m) (𝓞 E)) : Prop :=
  ∀ i j, (p.val : (prism p).R E)^L ∣
    (LinearMap.toMatrix' F.symm.toLinearMap) i j - (prism p).const E (M i j)

/-- Spectral 7979–8000. Original integral rows, a local tensor flag,
one sector. Precision precedes the scalar, floor and row enumeration.
Only the second part assumes independence. -/
theorem lemma_6_19 (hκ : 0 < κ) (hF : Transport.OverBase F.symm) (hw : ∀ j, 0 ≤ w j) :
    let g' := tag (v := v) e g
    (∀ H : ℝ, 0 < H → (∀ j, w j ≤ H) →
      ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ L ≥ L₀,
        (∃ M, RepresentsFlag v.resPrime F L M) ∧
        ∃ d₀ : ℕ, L < d₀ ∧ ∀ d ≥ d₀, ∀ M, RepresentsFlag v.resPrime F L M →
          ∀ (P : ℕ) (b : ℝ) (U : List β), (∀ j, j ∈ U) →
          actual Z I L d A e g q a P M b U w H =
            BProbe.scale Z.U I (H * (∫ t in Ioi (0:ℝ), mass A q t / t) -
              ∫ u in base v.resPrime, truncation A g' q a F w P H u / u^2)) ∧
    (∀ hf : Free A g' a, ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 0 < P → ∀ H : ℝ,
      C * (1 + (-Real.log ‖(P:ℂ_[v.resPrime])‖)) < H →
      (∫ u in base v.resPrime, truncation A g' q a F w P H u / u^2) =
        (∫ u in base v.resPrime, Transport.cost (data A g' q a hf) F w u / u^2) +
        (-Real.log ‖(P:ℂ_[v.resPrime])‖) * ∫ t : ℝ, mass A q t / t^2) := by
  intro g'
  refine ⟨?_,fun hf => original_stabilization A g' q a F w hf hw⟩
  intro H hH hle
  obtain ⟨L₀,h₀,h⟩ := thresholds A q H
  refine ⟨L₀,h₀,fun L hL => ⟨matrixLift F hF L,?_⟩⟩
  obtain ⟨d₀,hd,h'⟩ := h L hL
  refine ⟨d₀,hd,fun d hh M hM P b U hU => ?_⟩
  obtain ⟨R,hr,hb,hReady⟩ := h' d hh
  cases L with
  | zero => omega
  | succ l =>
    exact capacity (Z := Z) I A e g q a P M F b U w H R hκ hr hb hU hw hH hle hM hReady

end
end Erdos366.Cells
