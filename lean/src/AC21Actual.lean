import AC21Portal

namespace Erdos366.Prefix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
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

variable {δ α : Type} [Fintype α] (ls : List δ) (pos : δ → α)
  (profiles : δ → Family v.resPrime β) (gal : δ → β → E ≃ₐ[ℚ] E)
  (ord : δ → β → ℕ) (slots : δ → List β)
local notation "base" => OAI.NumberTheory.Beal.Cone.up b
local notation "high" => OAI.NumberTheory.Beal.Cone.up (b+H)

theorem joined_floor :
    Probe.tap base ≤ joined Z I e L d b H ls pos profiles gal ord slots := by
  unfold joined
  induction ls with
  | nil => exact le_rfl
  | cons _ _ ih => exact ih.trans le_sup_left

variable {n v' s P₀ : ℕ} [NeZero P] [NeZero n] [NeZero v'] [NeZero s] [NeZero P₀]
  {ρ ε : Type} (U' : Plane) (hd : v.resPrime.val^L ∣ n) (hv : v' ∣ n) (hs : s ∣ n)
  (c : ℕ) (hp : P = P₀*c) (hc : Nat.Coprime c v') (hv' : P₀*v' ∣ P*n)
  (a : ρ → α → 𝓞 E) (l : List ρ) (flag : ε → α → 𝓞 E) (w : ε → Plane) (k : List ε)
local notation "J₀" => joined Z I e L d b H ls pos profiles gal ord slots
local notation "bb" => known Z.series I base high (coord α (red E (dvd_mul_right P n)))
local notation "MM" => Probe.pull J₀ base (fun _ => coord α (red E (dvd_mul_of_dvd_right hd P)))
local notation "AA" => graph Z.series I base U' hv' a l flag w k
local notation "TT" => known Z.series I base U' (coord α (red E (mul_dvd_mul_left P hs)))
local notation "mm" => Probe.pull J₀ base (fun _ => coord α (red E hd))
local notation "aa" => graph Z.series I base U' hv a l flag w k
local notation "scaleP" => (times (fun _ => α → ModO E n) P)
variable (hκ : 0 < κ) (hH : 0 ≤ H)
    (hf : ∀ i ∈ ls, FitsAt (profiles i) (ord i) H L d)
    (hb : ∀ z ∈ I, temp z (OAI.NumberTheory.Beal.Cone.up b) ≤ temp z U')
    (ht : ∀ z ∈ I, temp z U' ≤ temp z (OAI.NumberTheory.Beal.Cone.up (b+H)))
    (hw : ∀ j ∈ k, ∀ z ∈ I, temp z (OAI.NumberTheory.Beal.Cone.up b) ≤ temp z (w j))
    (hu : ∀ j ∈ k, ∀ z ∈ I, temp z (w j) ≤ temp z U')
    (kill : (joined Z I e L d b H ls pos profiles gal ord slots ⊓ Probe.tap U').pull (OAI.NumberTheory.Beal.Cone.up b) (times (fun _ => α → ModO E (v.resPrime.val^L)) s) ≤ Probe.tap (OAI.NumberTheory.Beal.Cone.up b))
include hp hc hκ hH hf hb ht hw hu kill in
/-- The remaining annihilation test is on the actual join at one precision.
It contains no graph, flag, residue prefix or larger quotient. -/
theorem actual :
    triple bb MM AA TT = pair bb MM AA ∧
    (triple bb MM AA TT).cap base - (bb).cap base =
      ((J₀).pull base (times (fun _ => α → ModO E (v.resPrime.val^L)) P)).cap base -
      ((((mm).pull base scaleP) ⊔ aa).cap base - (aa).cap base) := by
  obtain ⟨hj,hp'⟩ := jets_fitted Z I e L d P b H ls pos profiles gal ord slots hκ hH hf
  have h0 := joined_floor Z I e L d b H ls pos profiles gal ord slots
  obtain ⟨he,hc'⟩ := portal base U' high hd hv hs c hp hc hv' a l flag w k J₀
    hb ht hw hu hj h0 hp' kill
  exact ⟨he,hc'.trans (congrArg (fun x => x - ((((mm).pull base scaleP) ⊔ aa).cap base -
    (aa).cap base)) (scaled_price (P := P) base hd J₀))⟩

end
end Erdos366.Prefix
