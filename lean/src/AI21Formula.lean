import AI21Basis
import AI21Bound
import AI21Volume
import AH21End

namespace Erdos366.HeadBlock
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
variable [Fintype β] {k : ℕ}
open Erdos366.GraphLift
variable {γ : Type} [Fintype γ] (D : Fin m → Fin k → 𝓞 E)
  (w : Fin k → ℝ) (a : ℝ) (sep : Separate A g pos)
  (V : Table A q γ E k)
local notation "π₀" => layout m k
local notation "w₀" => (fun j => a + w j)
local notation "g₀" => (tag (v := v) e g)

/-- One outer block. The two terms on the right are formed on the
outer coordinates alone. The determinant and contact terms are unchanged. -/
def FirstCost [NeZero P] {n Q : ℕ} [NeZero n] [NeZero Q]
    (s : ℕ) (hd : p^L ∣ n) (hs : p^s ∣ n) (he : Q ∣ P*n)
    (N : Mat k (ModO E Q)) (F : Coordinates v.resPrime E k) : Prop :=
  let J := Prefix.joined Z I e L d b H U (left π₀ ∘ pos) (fun _ => A)
    (fun _ => g) (fun _ => q) (fun i => [i])
  let B := Prefix.known Z.series I (up b) (up (b+H))
    (Prefix.coord (Fin (m+k)) (Prefix.red E (dvd_mul_right P n)))
  let M := J.pull (up b) (fun _ => Prefix.coord (Fin (m+k))
    (Prefix.red E (dvd_mul_of_dvd_right hd P)))
  let G := Prefix.forms Z.series I (up b) (dvd_refl (P*n))
      (difference (left π₀) (fun i => BlockFlag.pad π₀ (D i))) (fun _ => up (b+t)) Finset.univ.toList ⊔
    tapsAt π₀ he Z.series I (up b) (fun j => up (b+(a+w j))) N Finset.univ.toList
  let T := Prefix.known Z.series I (up b) (up (b+t))
    (Prefix.coord (Fin (m+k)) (Prefix.red E (mul_dvd_mul_left P hs)))
  ∀ color : ℝ → γ, (∀ y, MeasurableSet {u | color u = y}) →
    Valid g₀ q pos D V →
    (Prefix.triple B M G T).cap (up b) - B.cap (up b) =
      BProbe.scale Z.U I (a * originalMass A q + outerVolume g₀ q V F w color -
        determinantCost g₀ q pos D V color - contact_total A e g q pos sep)

theorem first_cost [NeZero P] {n Q : ℕ} [NeZero n] [NeZero Q]
    (s : ℕ) (hd : p^L ∣ n) (hs : p^s ∣ n) (he : Q ∣ P*n)
    (N : Mat k (ModO E Q)) {S : Type} [CommRing S]
    (φ : S →+* (prism v.resPrime).R E) (B : Mat k S) (hB : IsUnit B)
    {M : ℝ} (hM : 0 ≤ M) (hb : Enough g₀ q pos D V (outside φ B hB) M)
    (hg : ∀ j, M ≤ t - (a+w j))
    (h : Adjusted Z I A e g q L d P b U H t pos π₀ D w₀ sep s hd hs he N
      (coordinates π₀ φ B hB)) :
    FirstCost Z I A e g q L d P b U H t pos D w a sep V s hd hs he N (outside φ B hB) := by
  intro color hc hv
  obtain ⟨Y,⟨hy,heq⟩,_⟩ := h.2 color hc V hv
  rw [flag_diagonal] at heq
  have hw (j) := sub_nonneg.mp (hM.trans (hg j))
  have hvol := volume_split g₀ q pos D V Y (outside φ B hB) w color hc hv t a hw
    (fun i j => (hb hv Y hy i).trans (hg j))
  exact heq.trans (congrArg (fun x => BProbe.scale Z.U I
    (x - determinantCost g₀ q pos D V color - contact_total A e g q pos sep)) hvol)

end
end Erdos366.HeadBlock
