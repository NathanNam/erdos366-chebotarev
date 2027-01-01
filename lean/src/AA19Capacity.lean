import AA19Source
import AA19GridExists
import AA19Gain
import AA19Limit
import AA19Error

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

/-- Conditional cost at the true depths on the original bands. The precision
and the root are fixed before choosing any tolerance. Repeated or dependent
rows are allowed. The multiplier need not be a unit. -/
theorem capacity (hκ : 0 < κ) (hr : (v.resPrime.val:ℝ) ≤ R) (hb : support A ⊆ Iic R)
    (hU : ∀ j, j ∈ U) (hw : ∀ j, 0 ≤ w j) (hH : 0 < H) (hle : ∀ j, w j ≤ H)
    (hM : ∀ i j, (v.resPrime.val : (prism v.resPrime).R E)^(l+1) ∣
      (LinearMap.toMatrix' F.symm.toLinearMap) i j - (prism v.resPrime).const E (M i j))
    (hrd : Ready A q (R*H) (l+1) d) :
    actual Z I (l+1) d A e g q a P M b U w H =
      BProbe.scale Z.U I (H * (∫ t in Ioi (0:ℝ), mass A q t / t) -
        ∫ u in base v.resPrime, truncation A (tag (v := v) e g) q a F w P H u / u^2) := by
  let C := (Fintype.card (Over.Ix E):ℝ) * (l+1:ℕ) * (R * width (support A))
  refine sandwich Z.U I _ _ (U.length * C) (m * C) (weight A q) ?_
  intro ε hε
  obtain ⟨γ,fin,c,hc,t,x,hx,ht,hx',ht',h⟩ := grid_exists A w H hw hH hle ε hε
  let V := fun j => onBase A c fun i => nu v.resPrime (t i j)
  let G := fromPieces A c fun i => nu v.resPrime (x i)
  have hv (j) : Near (base v.resPrime) (w j) ε (V j) :=
    base_near A c hc _ (hw j) hε.le (fun _ => height_nonneg _ _) fun i u hu =>
      (h i u hu).2.2 j
  have hg (j) : Near (A.active j) H ε (G j) :=
    label_near A c hc _ hH.le hε.le (fun _ => height_nonneg _ _) (fun i u hu =>
      ⟨(h i u hu).1,(h i u hu).2.1⟩) j
  have hh := directed (Z := Z) I A e g q a P M b U w H R hκ hr hb
    hrd.1 hrd.2.1 hw hH hle ε hε V G hv hg
  have hcap := original_increment (Z := Z) I A c e g q a P M F t x b U hU hc hκ hM hrd
    hx ht (fun i => (hx' i).trans (mul_le_mul_of_nonneg_right hr hH.le)) ht'
  change sectorGain Z I (l+1) d e g q a P M b U V G = _ at hcap
  dsimp only at hh
  rw [hcap] at hh
  exact ⟨_,hh.1,hh.2,step_error A c hc (tag (v := v) e g) q a P F w H t x hx ht ε hε h⟩

end
end Erdos366.Cells
