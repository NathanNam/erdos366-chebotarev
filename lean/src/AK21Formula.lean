import AK21Volume
import AK21Uniform
import AI21Formula

namespace Erdos366.ManyBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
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
variable (t : ℝ)

variable (pos : β → Fin m)

open Erdos366.Depth
open Erdos366.Primary Erdos366.BlockFlag
open Erdos366.Fibres
open scoped TensorProduct
open Erdos366.HeadBlock Erdos366.GraphLift
variable [Fintype β] {k l : ℕ} {γ : Type} [Fintype γ]
  (D : Fin m → Fin l → 𝓞 E) (B₀ : Plan k l) (a : ℕ → ℝ) (sep : Separate A g pos)
  (V : Table A q γ E l) (r : Allocation A q γ)
local notation "π₀" => layout m l
local notation "d₀" => (shifted B₀ a)
local notation "g₀" => (tag (v := v) e g)

/-- The same rows, taps, contacts and determinant correction as in the
one-block formula. The sum uses the leading restrictions for every block. -/
def ManyCost [NeZero P] {n Q : ℕ} [NeZero n] [NeZero Q]
    (s : ℕ) (hd : p^L ∣ n) (hs : p^s ∣ n) (he : Q ∣ P*n)
    (N : Mat l (ModO E Q)) {S : Type} [CommRing S]
    (φ : S →+* (prism v.resPrime).R E) (X : Bases S B₀) : Prop :=
  let J := Prefix.joined Z I e L d b H U (left π₀ ∘ pos) (fun _ => A)
    (fun _ => g) (fun _ => q) (fun i => [i])
  let B := Prefix.known Z.series I (up b) (up (b+H))
    (Prefix.coord (Fin (m+l)) (Prefix.red E (dvd_mul_right P n)))
  let M := J.pull (up b) (fun _ => Prefix.coord (Fin (m+l))
    (Prefix.red E (dvd_mul_of_dvd_right hd P)))
  let W := Prefix.forms Z.series I (up b) (dvd_refl (P*n))
      (difference (left π₀) (fun i => BlockFlag.pad π₀ (D i))) (fun _ => up (b+t)) Finset.univ.toList ⊔
    tapsAt π₀ he Z.series I (up b) (fun j => up (b + d₀ j)) N Finset.univ.toList
  let T := Prefix.known Z.series I (up b) (up (b+t))
    (Prefix.coord (Fin (m+l)) (Prefix.red E (mul_dvd_mul_left P hs)))
  ∀ color : ℝ → γ, (∀ y, MeasurableSet {u | color u = y}) →
    Valid g₀ q pos D V → Directed q B₀ g₀ r V →
    (Prefix.triple B M W T).cap (up b) - B.cap (up b) =
      BProbe.scale Z.U I ((∑ j ∈ Finset.range k,
        (a j * blockMass q r color j + blockVolume q B₀ φ X g₀ r V color j)) -
        determinantCost g₀ q pos D V color - contact_total A e g q pos sep)

theorem many_cost [NeZero P] {n Q : ℕ} [NeZero n] [NeZero Q]
    (s : ℕ) (hd : p^L ∣ n) (hs : p^s ∣ n) (he : Q ∣ P*n)
    (N : Mat l (ModO E Q)) {S : Type} [CommRing S]
    (φ : S →+* (prism v.resPrime).R E)
    (X : Bases S B₀)
    (hg : Fits q B₀ φ X g₀ r V a)
    (h : FirstCost Z I A e g q L d P b U H t pos D d₀ 0 sep V s hd hs he N
      (frame B₀ φ X)) :
    ManyCost Z I A e g q L d P b U H t pos D B₀ a sep V r s hd hs he N φ X := by
  intro color hc hv ho
  have heq := h color hc hv
  rw [zero_mul,zero_add,volume_many q B₀ φ X g₀ r V color hc ho a hg] at heq
  simpa only [zero_add] using heq

end
end Erdos366.ManyBlocks
