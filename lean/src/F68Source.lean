import F68Transfer

namespace Erdos366.Frob
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}

variable [IsGalois ℚ E] (Z) (I : Sector)
variable (ι : E →+* ℂ_[v.resPrime]) (σ g₀ : Gal(E/ℚ)) {i : ℕ}

/-- Spectral 6.8(v), lines 6844–6852. Height f above floor a on p^i b.
The chosen σ is any arithmetic Frobenius at the specified w. -/
theorem theorem_6_8_v (w : PPlace E v.resPrime) (hι : PPlace.ofHom v.resPrime ι = w)
    (hσ : IsArithFrobAt ℤ σ w.val.asIdeal) (a : ℝ)
    (hκ : 0 < κ) (hi : 1 ≤ i) (hk : 1 ≤ k) (hkj : k ≤ j)
    (hj : j ≤ J) (hn : 1 ≤ n) (hl : J+n-1 ≤ L) (hm : L < m)
    (hb : IsBand b) (hf : Window 0 f)
    (hs : ∀ᵐ z ∂logHaar, z ∉ liftedBand ((p:ℝ)^i) b → f z = 0)
    (he : ∀ᵐ z ∂logHaar, z ∈ liftedBand ((p:ℝ)^i) b →
      z * f z ≤ min (n:ℝ) ((p:ℝ)^(m-L)) * Real.log p)
    (hd : ∀ᵐ z ∂logHaar, z ∈ liftedBand ((p:ℝ)^i) b →
      z * f z ≤ ((j-k+1:ℕ):ℝ) * (Real.log p / w.val.e)) :
    let V := arithmetic Z I ι (σ^i * g₀) a k L m f
    let U := arithmetic Z I ι g₀ a j L m (fun z => f ((p:ℝ)^i*z))
    IsBand (liftedBand ((p:ℝ)^i) b) ∧
    Admissible b (top v.resPrime n L m) (fun z => f ((p:ℝ)^i*z)) ∧
    V ≤ U ∧ (k = j → V = U) := by
  have hp := prime_gt v.resPrime
  refine ⟨lifted_band (pow_pos (zero_lt_one.trans hp) _) hb,
    rescaled v.resPrime ⟨hf,hs,he⟩,?_⟩
  exact transfer Z I ι σ g₀ w hι hσ a hκ hi hk hkj hj hn hl hm hf
    (global_bound (top_nonneg ..) hs he)
    (global_bound (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (Real.log_pos hp).le (Nat.cast_nonneg _))) hs hd)

/-- The unramified case at r = k = 1, including the energy endpoint. -/
theorem ordinary (w : PPlace E v.resPrime) (hι : PPlace.ofHom v.resPrime ι = w)
    (hσ : IsArithFrobAt ℤ σ w.val.asIdeal) (h₁ : w.val.e = 1)
    (a : ℝ) (hκ : 0 < κ) (hj : 1 ≤ j)
    (hn : 1 ≤ n) (hl : j+n-1 ≤ L) (hm : L < m)
    (hf : Window 0 f) (he : ∀ᵐ z ∂logHaar, z * f z ≤ top v.resPrime n L m)
    (hd : ∀ᵐ z ∂logHaar, z * f z ≤ (j:ℝ)*Real.log p) :
    arithmetic Z I ι (σ * g₀) a 1 L m f ≤
      arithmetic Z I ι g₀ a j L m (fun z => f ((p:ℝ)*z)) := by
  have h : ∀ᵐ z ∂logHaar, z * f z ≤ ((j-1+1:ℕ):ℝ) * (Real.log p / w.val.e) := by
    rwa [Nat.sub_add_cancel hj,h₁,Nat.cast_one,div_one]
  simpa only [pow_one] using
    (transfer Z I ι σ g₀ w hι hσ a hκ (le_refl 1) (le_refl 1) hj le_rfl hn hl hm hf he h).1

end
end Erdos366.Frob
