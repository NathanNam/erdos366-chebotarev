import AA19Fit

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

/-- The actual profile for a finite partition, with the same floor for
every reading. Frequencies from different labels need not be distinct. -/
def actual (Z : ScaledModel v κ) (I : Sector) (L d : ℕ) (A : Family v.resPrime β)
    (e : E →+* ℂ_[v.resPrime]) (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (a : β → Fin m → 𝓞 E) (P : ℕ) (M : Matrix (Fin m) (Fin m) (𝓞 E))
    (b : ℝ) (U : List β) (w : Fin m → ℝ) (H : ℝ) :=
  sectorGain Z I L d e g q a P M b U (fun j => depth (base v.resPrime) (w j))
    (fun j => depth (A.active j) H)

theorem directed (hκ : 0 < κ) (hr : (v.resPrime.val:ℝ) ≤ R) (hb : support A ⊆ Iic R)
    (hd : l+1 < d) (hX : R*H ≤ ceiling v.resPrime (l+1) d)
    (hw : ∀ j, 0 ≤ w j) (hH : 0 < H) (hle : ∀ j, w j ≤ H)
    (ε : ℝ) (hε : 0 < ε) (V : Fin m → ℝ → ℝ) (G : β → ℝ → ℝ)
    (hv : ∀ j, Near (base v.resPrime) (w j) ε (V j))
    (hg : ∀ j, Near (A.active j) H ε (G j)) :
    let D := actual Z I (l+1) d A e g q a P M b U w H
    let D' := sectorGain Z I (l+1) d e g q a P M b U V G
    let C := (Fintype.card (Over.Ix E):ℝ) * (l+1:ℕ) * (R * width (support A))
    D - D' ≤ BProbe.scale Z.U I (ε * (U.length * C)) ∧
      D' - D ≤ BProbe.scale Z.U I (ε * (m * C)) := by
  have hp := (zero_lt_one.trans (Read366.pgt v.resPrime)).trans_le hr
  have hsub : base v.resPrime ⊆ support A := subset_union_left
  have hg' (j) := Near.fitted Z (hg j) (A.band j) ((active_sub A j).trans hb)
    hH.le le_rfl hp.le hκ hd hX
  have hv' (j) := Near.fitted Z (hv j) (base_band _) (hsub.trans hb)
    (hw j) (hle j) hp.le hκ hd hX
  have h := mesh_bound I e g q a b U M P hκ (fun j => (hg' j).1) (fun j => (hg' j).2)
    (fun j => (hv' j).1) (fun j => (hv' j).2) (support_band A) (mul_pos hp hε)
    (fun j => depth_window (A.band j) hH.le) (fun j => (hg j).win)
    (fun j => depth_window (base_band _) (hw j)) (fun j => (hv j).win)
    (fun j => (hg j).level_bound (active_sub A j) hb hε.le hp.le)
    (fun j => (hv j).level_bound hsub hb hε.le hp.le)
  intro D D' C
  refine ⟨h.1.trans (le_of_eq (congrArg (BProbe.scale Z.U I) ?_)),
    h.2.trans (le_of_eq (congrArg (BProbe.scale Z.U I) ?_))⟩ <;> unfold C <;> ring

end
end Erdos366.Cells
