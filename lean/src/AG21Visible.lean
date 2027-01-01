import AG21Action
import AG21Primes

namespace Erdos366.BlockFlag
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
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type} {m : ℕ}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val
open Erdos366.Scalar
variable (a : β → Fin m → 𝓞 E) (t : ℝ)

variable (pos : β → Fin m) {α : Type} [Fintype α] (x : Fin m → α)

open Erdos366.Depth
open Erdos366.Primary
open Erdos366.Fibres
open scoped TensorProduct
variable {k r : ℕ}

variable (π : Layout m k r) (D : Fin m → Fin k → 𝓞 E) (w : Fin k → ℝ)
    (sep : Separate A g pos) {cut : ℕ} {C : ℝ}

/-- Equality at all H ≥ t, with the same actual residue taps as Gap. -/
def Visible [NeZero P] {n Q : ℕ} [NeZero n] [NeZero Q]
    (s : ℕ) (hd : p^L ∣ n) (hs : p^s ∣ n) (he : Q ∣ P*n)
    (N : Mat k (ModO E Q)) : Prop :=
  let J := Prefix.joined Z I e L d b H U (left π ∘ pos) (fun _ => A)
    (fun _ => g) (fun _ => q) (fun i => [i])
  let B := Prefix.known Z.series I (up b) (up (b+H))
    (Prefix.coord (Fin r) (Prefix.red E (dvd_mul_right P n)))
  let M := J.pull (up b) (fun _ => Prefix.coord (Fin r) (Prefix.red E (dvd_mul_of_dvd_right hd P)))
  let G := Prefix.forms Z.series I (up b) (dvd_refl (P*n))
      (difference (left π) (fun i => pad π (D i))) (fun _ => up (b+t)) Finset.univ.toList ⊔
    tapsAt π he Z.series I (up b) (fun j => up (b+w j)) N Finset.univ.toList
  let T := Prefix.known Z.series I (up b) (up (b+t))
    (Prefix.coord (Fin r) (Prefix.red E (mul_dvd_mul_left P hs)))
  Prefix.triple B M G T = Prefix.pair B M G

variable (ht : 0 ≤ t) (ha : Above A e g q t pos cut) (hH : t ≤ H)
    (hf : FitsAt A q H L d) (hκ : 0 < κ) (hu : ∀ i, i ∈ U)
    (hw : ∀ j, 0 ≤ w j) (hle : ∀ j, w j ≤ t)

include ha hH hf hκ hu hw hle in
theorem visible [NeZero P] {n v' P₀ Q : ℕ} [NeZero n] [NeZero v'] [NeZero P₀] [NeZero Q]
    (s : ℕ) (hs : cut ≤ s) (hd : p^L ∣ n) (hv : v' ∣ n) (hsn : p^s ∣ n)
    (c : ℕ) (hp : P = P₀*c) (hc : Nat.Coprime c v') (hQ : Q = P₀*v') (he : Q ∣ P*n)
    (N : Mat k (ModO E Q)) :
    Visible Z I A e g q L d P b U H t pos π D w s hd hsn he N := by
  subst Q
  choose f hf' using fun i j => modO_surjective (N i j)
  let M : Mat k (𝓞 E) := Matrix.of f
  have hM : M.map (modO (P₀*v')) = N := Matrix.ext fun i j => hf' i j
  have h := ha H hH L d hf Z I hκ (left π) (left_inj π) b U hu s hs P hd hv hsn c hp hc he
    (difference (left π) (fun i => pad π (D i))) Finset.univ.toList
    (outerRows π M) (fun j => up (b+w j)) Finset.univ.toList
    (fun j _ z _ => by simp [hw j]) (fun j _ z _ => by simp [hle j])
  have h₁ := h.1
  unfold Prefix.graph at h₁
  rw [taps_agree,hM] at h₁
  exact h₁

end
end Erdos366.BlockFlag
