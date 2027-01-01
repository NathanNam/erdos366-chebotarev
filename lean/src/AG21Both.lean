import AG21Visible
import AG21Full
import AG21Primary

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


/-- The first conclusion holds throughout the allowed height range.
Only the capacity identity requires High. The local and full quotient
readings have different coefficient rings and different moduli. -/
def Both (C : ℝ) [NeZero P] {n : ℕ} [NeZero n]
    (s : ℕ) (hd : p^L ∣ n) (hsn : p^s ∣ n) : Prop :=
  (∀ B : Mat k (Local v.resPrime E), ∀ hB : IsUnit B,
    let N := B.map (residue v.resPrime E (exponent v.resPrime P + L))
    let he := tap_dvd (p' := v.resPrime) L P hd
    Visible Z I A e g q L d P b U H t pos π D w s hd hsn he N ∧
    (High v.resPrime C P H →
      Gap Z I A e g q L d P b U H t pos π D w sep s hd hsn he N
        (coordinates π (Transport.coeff v.resPrime E) B hB))) ∧
  (∀ B : Mat k (𝓞 E), ∀ hB : IsUnit B,
    let N := B.map (modO (P*n))
    Visible Z I A e g q L d P b U H t pos π D w s hd hsn (dvd_refl (P*n)) N ∧
    (High v.resPrime C P H →
      Gap Z I A e g q L d P b U H t pos π D w sep s hd hsn (dvd_refl (P*n)) N
        (coordinates π ((prism v.resPrime).const E) B hB)))

theorem both_flags (ht : 0 ≤ t) (ha : Above A e g q t pos cut)
    (hh : PortalAt A e g q t pos sep cut C) (hH : t ≤ H)
    (hf : Available A q H L d) (hκ : 0 < κ) (hu : ∀ i, i ∈ U)
    (hw : ∀ j, 0 ≤ w j) (hle : ∀ j, w j ≤ t)
    [NeZero P] {n : ℕ} [NeZero n] (s : ℕ) (hs : cut ≤ s)
    (hd : p^L ∣ n) (hsn : p^s ∣ n) (hn : exponent v.resPrime n = L) :
    Both Z I A e g q L d P b U H t pos π D w sep C s hd hsn := by
  have hfac : n = cofactor v.resPrime n * p^L := by
    rw [mul_comm,← hn,factor]
  have hcop := prime_to v.resPrime n L
  constructor
  · intro B hB
    refine ⟨?_,fun high => local_flag Z I A e g q L d P b U H t pos π D w sep ht hh
      high hf hκ hu hw hle s hs hd hsn _ hfac hcop B hB⟩
    exact visible Z I A e g q L d P b U H t pos π D w ha hH hf.2.1 hκ hu hw hle
      s hs hd hd hsn (cofactor v.resPrime P) (factor v.resPrime P).symm
      (prime_to v.resPrime P L) (pow_add p (exponent v.resPrime P) L)
      (tap_dvd (p' := v.resPrime) L P hd) _
  · intro B hB
    refine ⟨?_,fun high => full_flag Z I A e g q L d P b U H t pos π D w sep ht hh
      high hf hκ hu hw hle s hs hd hsn _ hfac hcop B hB⟩
    exact visible Z I A e g q L d P b U H t pos π D w ha hH hf.2.1 hκ hu hw hle
      s hs hd (dvd_refl n) hsn 1 (mul_one P).symm (Nat.coprime_one_left n)
      rfl (dvd_refl (P*n)) _

end
end Erdos366.BlockFlag
