import AG21Apply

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
variable [Fintype β] {k r : ℕ}

variable (π : Layout m k r) (D : Fin m → Fin k → 𝓞 E) (w : Fin k → ℝ)
    (sep : Separate A g pos) {cut : ℕ} {C : ℝ}

variable (ht : 0 ≤ t) (hh : PortalAt A e g q t pos sep cut C)
    (hH : High v.resPrime C P H) (hf : Available A q H L d) (hκ : 0 < κ)
    (hu : ∀ i, i ∈ U) (hw : ∀ j, 0 ≤ w j) (hle : ∀ j, w j ≤ t)

theorem tap_dvd {p' : Nat.Primes} {n : ℕ} (P : ℕ) (hd : p'.val^L ∣ n) :
    p'.val ^ (exponent p' P + L) ∣ P*n := by
  rw [pow_add]
  exact primary_flag_dvd p' P n hd

include ht hh hH hf hκ hu hw hle in
theorem local_flag [NeZero P] {n : ℕ} [NeZero n]
    (s : ℕ) (hs : cut ≤ s) (hd : p^L ∣ n) (hsn : p^s ∣ n)
    (c' : ℕ) (hn : n = c' * p^L) (hc' : c'.Coprime (p^L))
    (B : Mat k (Local v.resPrime E)) (hB : IsUnit B) :
    Gap Z I A e g q L d P b U H t pos π D w sep s hd hsn
      (tap_dvd (p' := v.resPrime) L P hd)
      (B.map (residue v.resPrime E (exponent v.resPrime P + L)))
      (coordinates π (Transport.coeff v.resPrime E) B hB) := by
  obtain ⟨M,hm⟩ := lift_exists B (exponent v.resPrime P + L)
  have hr := local_represents π B hB M hm (Nat.le_add_left L _)
  have hg := represented Z I A e g q L d P b U H t pos π D w sep ht hh hH hf hκ hu hw hle
    s hs hd hd hsn (cofactor v.resPrime P) (factor v.resPrime P).symm
    (prime_to v.resPrime P L) (pow_add p (exponent v.resPrime P) L)
    (tap_dvd (p' := v.resPrime) L P hd) c' hn hc' (dvd_refl _) M _ hr
  unfold Matches at hm
  rw [hm] at hg
  exact hg

end
end Erdos366.BlockFlag
